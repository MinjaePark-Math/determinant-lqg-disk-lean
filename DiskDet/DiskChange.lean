import DiskDet.DiskData
import DiskDet.SeriesReadback
import DiskDet.ModeAnomaly

/-! # The change of both charges on the Sobolev disk
From the boundary translation identity C.1 we derive all finite-dimensional
likelihoods and the required error bounds. The measure being tilted lives
on the observed centered field. No independence of harmonic modes, convergence
of the tilted remainder, or a priori second moment is stipulated. -/
open Filter MeasureTheory Topology
open scoped ENNReal
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1200000
namespace DiskDet.Sobolev
noncomputable section
namespace Change
open SequenceLaw Readout ModeChange ModeChange.TranslationTail

variable (B : SmoothBasis)
variable {P Q : Measure State} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {a b : Charges} {ζ : ℂ} {r t : ℝ} {det : (ℂ → ℝ) → ℝ}

def centeredDisk (a : Charges) (P : Measure State) [IsProbabilityMeasure P] :
    ProbabilityMeasure H0 :=
  ProjectionLimit.asProbability ((sampleLaw a.q P).map (centeredSample B))
    (Measure.isProbabilityMeasure_map (measurable_centeredSample B).aemeasurable)

def extract (n m : ℕ) (w : H0) : Block n (2*m) :=
  (firstModes n (coordinates B w).1.1,firstModes (2*m) (coordinates B w).1.2)

theorem measurable_extract (n m : ℕ) : Measurable (extract B n m) :=
  ((measurable_firstModes _).comp (measurable_coordinates B).fst.fst).prodMk
    ((measurable_firstModes _).comp (measurable_coordinates B).fst.snd)

theorem extract_sample (d : Admissible P a ζ r) (n m : ℕ) :
    extract B n m ∘ centeredSample B =ᵐ[sampleLaw a.q P] head n m := by
  unfold sampleLaw
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (bulk_ae B a.hq),
    Measure.quasiMeasurePreserving_snd.ae d.converges] with z hx hy
  have he := coordinates_series B z.1 z.2.1 0 hx hy.summable
  rw [zero_smul,add_zero,hy.tsum_eq] at he
  simp only [Function.comp_apply,extract,centeredSample,he,head]

/-- Equation (mode-weight) at N = i.1, M = i.2. The two corrections are
expectations of powers of concrete perimeter integrals. -/
def density (det : (ℂ → ℝ) → ℝ) (ζ : ℂ) (a b : Charges) (P Q : Measure State)
    (r t : ℝ) (i : ℕ × ℕ) (w : H0) :=
  ENNReal.ofReal (modeWeight B det ζ a b (expectedPower P (rate a) r)
    (expectedPower Q (rate b) t) (extract B i.1 i.2 w))

def reweighted (det : (ℂ → ℝ) → ℝ) (ζ : ℂ) (a b : Charges)
    (P Q : Measure State) [IsProbabilityMeasure P] (r t : ℝ) (i : ℕ × ℕ) :=
  let μ := (centeredDisk B a P).toMeasure
  μ.withDensity (DiskDet.Boundary.normalize μ (density B det ζ a b P Q r t i))

variable (hdet : PolyakovAlvarez det) (d : Admissible P a ζ r) (e : Admissible Q b ζ t)
include hdet d e

theorem density_eq (i : ℕ × ℕ) :
    density B det ζ a b P Q r t i =
      ratioAt (diskData B d) (diskData B e) ζ i ∘ extract B i.1 i.2 := by
  funext w
  change ENNReal.ofReal (modeWeight B det ζ a b (expectedPower P (rate a) r)
    (expectedPower Q (rate b) t) (extract B i.1 i.2 w)) =
    ENNReal.ofReal (weight ζ a b (harmonicHead d i.2).correction
      (harmonicHead e i.2).correction (extract B i.1 i.2 w))
  rw [modeWeight_eq B hdet,harmonic_correction,harmonic_correction]

theorem reweighted_eq (i : ℕ × ℕ) :
    reweighted B det ζ a b P Q r t i =
      (tilted (diskData B d) (diskData B e) ζ i).map (centeredSample B) := by
  let R := ratioAt (diskData B d) (diskData B e) ζ i
  have hm : Measurable R :=
    (measurable_weight ζ a b (harmonicHead d i.2).measurable_correction
      (harmonicHead e i.2).measurable_correction).ennreal_ofReal
  let D := density B det ζ a b P Q r t i
  have hD : Measurable D := by
    unfold D
    rw [density_eq B hdet d e]
    exact hm.comp (measurable_extract _ _ _)
  let X := centeredSample B
  let μ := sampleLaw a.q P
  have hX := measurable_centeredSample B
  have he : D ∘ X =ᵐ[μ] R ∘ head i.1 i.2 := by
    unfold D
    rw [density_eq B hdet d e]
    filter_upwards [extract_sample B d i.1 i.2] with z hz
    exact congrArg R hz
  change (μ.map X).withDensity (DiskDet.Boundary.normalize (μ.map X) D) =
    (μ.withDensity (DiskDet.Boundary.normalize μ (R ∘ head i.1 i.2))).map X
  have hn : Measurable (DiskDet.Boundary.normalize (μ.map X) D) := hD.div_const _
  rw [map_density_comp μ hX hn]
  apply congrArg (Measure.map X)
  apply withDensity_congr_ae
  have hE : (∫⁻ w, D w ∂μ.map X) = ∫⁻ z, R (head i.1 i.2 z) ∂μ :=
    (lintegral_map hD hX).trans (lintegral_congr_ae he)
  filter_upwards [he] with z hz
  simp only [Function.comp_apply, DiskDet.Boundary.normalize,hE] at hz ⊢
  rw [hz]

def sumPair {n k : ℕ} (v : Block n k) : H0 × H0 :=
  (∑ i, v.1 i • bulk B.e i.val, ∑ j, v.2 j • harmonicImage j.val)

def cutoffPair (i : ℕ × ℕ) : H0 → H0 × H0 := sumPair B ∘ extract B i.1 i.2

/-- Proposition 4.10 and Theorem 1.8(ii) for the centered disk laws.
The two laws may have different translation exponents. -/
theorem change_disk :
    (∀ i, IsProbabilityMeasure (reweighted B det ζ a b P Q r t i) ∧
      (reweighted B det ζ a b P Q r t i).map (cutoffPair B i) =
        (centeredDisk B b Q).toMeasure.map (cutoffPair B i)) ∧
    ∃ laws : ℕ × ℕ → ProbabilityMeasure H0,
      (∀ i, (laws i).toMeasure = reweighted B det ζ a b P Q r t i) ∧
      Tendsto laws atTop (𝓝 (centeredDisk B b Q)) := by
  have hM : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop :=
    tendsto_atTop.mpr fun m => (eventually_ge_atTop (m,m)).mono fun _ h => h.2
  obtain ⟨hf,laws,hl,hlim⟩ := change_boundary (diskData B d) (diskData B e)
    d.hζ (measurable_centeredSample B) (measurable_centeredSample B)
    (fun _ => measurable_evalBlock B) hM (diskData_loss B d) (diskData_loss B e)
  refine ⟨fun i => ?_,laws,fun i => (hl i).trans (reweighted_eq B hdet d e i).symm,hlim⟩
  rw [reweighted_eq B hdet d e]
  letI hp := (hf i).1
  have hx := measurable_centeredSample B
  refine ⟨Measure.isProbabilityMeasure_map hx.aemeasurable,?_⟩
  let U := tilted (diskData B d) (diskData B e) ζ i
  have hu : U ≪ sampleLaw a.q P := withDensity_absolutelyContinuous _ _
  have hr : Measurable (sumPair (n := i.1) (k := 2*i.2) B) := by unfold sumPair; fun_prop
  have hm := measurable_extract B i.1 i.2
  change (U.map (centeredSample B)).map (sumPair B ∘ extract B i.1 i.2) =
    ((sampleLaw b.q Q).map (centeredSample B)).map (sumPair B ∘ extract B i.1 i.2)
  rw [← Measure.map_map hr hm,← Measure.map_map hr hm,Measure.map_map hm hx,
    Measure.map_map hm hx,Measure.map_congr (hu.ae_le (extract_sample B d i.1 i.2)),
    Measure.map_congr (extract_sample B e i.1 i.2)]
  exact congrArg (Measure.map (sumPair B)) (hf i).2

end Change

end
end DiskDet.Sobolev
