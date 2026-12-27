import DiskDet.RadialRecovery
import DiskDet.FullFieldFinite

/-! # Normalizing the positive scalar restriction in Theorem 1.5 -/
open MeasureTheory Complex Set Metric Filter InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicKernel

namespace Chart
open HarmonicMass HalfPlane
local notation "Pstd" => Loops.coordinateLaw 1
attribute [local instance] prob_std

variable (c : Chart) {ι : Type} [Fintype ι]

open TwoCharge
open scoped ENNReal

def mass (q : ℝ) := constantLaw q (Ioi 0)

theorem mass_pos (q : ℝ) : mass q ≠ 0 := by
  have hac : (volume : Measure ℝ) ≪ constantLaw q := by
    unfold constantLaw
    apply withDensity_absolutelyContinuous' (by fun_prop)
    exact ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  intro h
  exact (isOpen_Ioi.measure_pos (μ := (volume : Measure ℝ)) (show (Ioi (0 : ℝ)).Nonempty from Set.nonempty_Ioi)).ne' (hac h)

theorem mass_fin {q : ℝ} (hq : 0 < q) : mass q ≠ ⊤ := by
  letI : IsFiniteMeasure ((constantLaw q).restrict (Ioi 0)) :=
    FullField.finite_constant_restrict (sq_pos_of_pos hq) bddBelow_Ioi
  rw [mass,← Measure.restrict_apply_univ]
  exact measure_ne_top _ _

def positive (B : SmoothBasis) (p q : ℝ) : Measure H0 :=
  (mass q)⁻¹ • (diskLaw B p q).restrict {h | 0 < constantPart B h}

def positiveSamples (B : SmoothBasis) (q : ℝ) : Measure SampleSpace :=
  (mass q)⁻¹ • (gaussianLaw B.e).toMeasure.prod
    ((Pstd).prod ((constantLaw q).restrict (Ioi 0)))

theorem restrict_samples (B : SmoothBasis) (q : ℝ) :
    (gaussianLaw B.e).toMeasure.prod ((Pstd).prod ((constantLaw q).restrict (Ioi 0))) =
      (samples B q).restrict {s | 0 < s.2.2} := by
  have h : {s : SampleSpace | 0 < s.2.2} = univ ×ˢ (univ ×ˢ Ioi 0) := by ext; simp
  rw [samples,h,← Measure.prod_restrict,← Measure.prod_restrict,Measure.restrict_univ,
    Measure.restrict_univ]

theorem positive_ac (B : SmoothBasis) (q : ℝ) :
    positiveSamples B q ≪ samples B q := by
  rw [positiveSamples,restrict_samples]
  exact Measure.AbsolutelyContinuous.mk fun s hs h => by
    rw [Measure.smul_apply,Measure.restrict_apply hs,measure_mono_null inter_subset_left h,smul_zero]

theorem positive_law (B : SmoothBasis) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    MeasurePreserving (assemble p q) (positiveSamples B q) (positive B p q) := by
  have hr := (assemble_law B hp hq).restrict_preimage
    (show MeasurableSet {h | 0 < constantPart B h} from measurableSet_lt
      measurable_const (measurable_constantPart B))
  have he : assemble p q ⁻¹' {h | 0 < constantPart B h} =ᵐ[samples B q]
      {s | 0 < s.2.2} := by
    filter_upwards [sample_constant B p q] with s hs
    change (0 < constantPart B (assemble p q s)) = (0 < s.2.2)
    rw [hs]
  rw [positiveSamples,restrict_samples,← Measure.restrict_congr_set he]
  exact hr.smul_measure _

theorem positive_coords (B : SmoothBasis) {q : ℝ} (hq : 0 < q) :
    MeasurePreserving (fun s => s.2.1) (positiveSamples B q) Pstd := by
  refine ⟨measurable_fst.comp measurable_snd,?_⟩
  change (positiveSamples B q).map (Prod.fst ∘ Prod.snd) = _
  rw [positiveSamples,Measure.map_smul,← Measure.map_map measurable_fst measurable_snd,
    Measure.map_snd_prod,measure_univ,one_smul,Measure.map_fst_prod,
    Measure.restrict_apply_univ,smul_smul]
  change ((mass q)⁻¹ * mass q) • Pstd = _
  rw [ENNReal.inv_mul_cancel (mass_pos q) (mass_fin hq),
    one_smul]

theorem prob_positive (B : SmoothBasis) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    IsProbabilityMeasure (positive B p q) := by
  constructor
  rw [← (positive_law B hp hq).map_eq,Measure.map_apply
    (measurable_assemble p q) MeasurableSet.univ,preimage_univ]
  have h := congrArg (fun μ : Measure (ℕ → ℝ) => μ Set.univ) (positive_coords B hq).map_eq
  simpa only [Measure.map_apply (positive_coords B hq).measurable MeasurableSet.univ,
    preimage_univ,measure_univ] using h

end Chart
end DiskDet.Sobolev

