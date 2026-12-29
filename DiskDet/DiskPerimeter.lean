import DiskDet.DiskCoupling
import DiskDet.ModeChangeParameters

/-! # Disk laws with finite boundary measures

Use the weak topology and its Borel sets on the space of finite positive
measures on the unit circle. All limits below use the *joint* weak topology.
The proofs work directly on a coupling, without any auxiliary assumptions on
metrization of the space of finite measures. -/
open Filter MeasureTheory Topology
open scoped ENNReal NNReal BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000
namespace DiskDet.Sobolev
noncomputable section
open SequenceLaw TwoCharge Readout

abbrev BoundaryPoint := ↥(Metric.sphere (0 : ℂ) 1)

/-- A distinct type to specify the choice of sigma algebra explicitly. -/
def Perimeter := FiniteMeasure BoundaryPoint

instance : TopologicalSpace Perimeter :=
  inferInstanceAs (TopologicalSpace (FiniteMeasure BoundaryPoint))
instance : MeasurableSpace Perimeter := borel _
instance : BorelSpace Perimeter := ⟨rfl⟩

def dilate (L : ℝ≥0) (ν : Perimeter) : Perimeter :=
  (fun μ : FiniteMeasure BoundaryPoint => L • μ) ν

theorem continuous_dilate (L : ℝ≥0) : Continuous (dilate L) := by
  change Continuous (fun ν : FiniteMeasure BoundaryPoint => L • ν)
  apply continuous_iff_continuousAt.mpr
  intro ν
  apply FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mpr
  intro f
  simp only [FiniteMeasure.smul_testAgainstNN_apply,smul_eq_mul]
  exact tendsto_const_nhds.mul
    (FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mp
      (show Tendsto (fun μ => μ) (𝓝 ν) (𝓝 ν) from tendsto_id) f)

abbrev DiskPair := H0 × Perimeter
abbrev Ensemble := ProbabilityMeasure DiskPair

/-- From the joint law of the unscaled harmonic part and unit boundary
length to the joint law of their Weyl and perimeter versions. -/
def background (β : ℝ) (L : ℝ≥0) (z : DiskPair) : DiskPair :=
  ((1 / ModeChange.boundaryCharge β) •
    (z.1 + (2 / β * Real.log L) • oneImage),dilate L z.2)

theorem background_continuous (β : ℝ) (L : ℝ≥0) : Continuous (background β L) := by
  unfold background
  exact Continuous.prodMk (by fun_prop) ((continuous_dilate L).comp continuous_snd)

def scaled (ρ : Ensemble) (β : ℝ) (L : ℝ≥0) : Ensemble :=
  ρ.map (background_continuous β L).measurable.aemeasurable

theorem scaled_harmonic {ρ : Ensemble} (hρ : ∀ᵐ z ∂ρ.toMeasure, WeakHarmonic z.1)
    (β : ℝ) (L : ℝ≥0) :
    ∀ᵐ z ∂(scaled ρ β L).toMeasure, WeakHarmonic z.1 := by
  rw [scaled,ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff (p := fun z : DiskPair => WeakHarmonic z.1)
    (background_continuous β L).measurable.aemeasurable
    (isClosed_weakHarmonic.preimage continuous_fst).measurableSet).mpr
  filter_upwards [hρ] with z hz
  exact (hz.add (weakHarmonic_one.smul _)).smul _

variable (B : SmoothBasis)

def addGaussian (p : ℝ) (z : DiskPair × H0) : DiskPair := (z.1.1 + (1/p) • z.2,z.1.2)

theorem continuous_addGaussian (p : ℝ) : Continuous (addGaussian p) := by
  unfold addGaussian
  fun_prop

def jointLaw (σ : Ensemble) (p : ℝ) : Ensemble :=
  (σ.prod (gaussianLaw B.e)).map (continuous_addGaussian p).measurable.aemeasurable

def qDisk (ρ : Ensemble) (p β : ℝ) (L : ℝ≥0) : Ensemble :=
  jointLaw B (scaled ρ β L) p

theorem jointLaw_eq (σ : Ensemble) {p : ℝ} (hp : 0 < p) :
    (jointLaw B σ p).toMeasure =
      (σ.toMeasure.prod (source p)).map (FixedBoundary.observe (bulk B.e)) := by
  have he : source p = (source 1).map (scale (1/p)) :=
    (full_transport_law (by norm_num) hp).symm
  have hs : Measurable (scale (1/p)) := by unfold scale; fun_prop
  have ho : Measurable (FixedBoundary.observe (B := Perimeter) (bulk B.e)) :=
    ((measurable_fst.comp measurable_fst).add
      ((measurable_field id _).comp measurable_snd)).prodMk (measurable_snd.comp measurable_fst)
  rw [jointLaw, ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,he]
  change (σ.toMeasure.prod ((source 1).map (field id (bulk B.e)))).map _ = _
  have e₁ := Measure.map_prod_map σ.toMeasure (source 1) measurable_id (measurable_field id (bulk B.e))
  have e₂ := Measure.map_prod_map σ.toMeasure (source 1) measurable_id hs
  rw [Measure.map_id] at e₁ e₂
  rw [e₁,e₂,Measure.map_map (continuous_addGaussian p).measurable
    (measurable_id.prodMap (measurable_field id _)),Measure.map_map ho (measurable_id.prodMap hs),
    standard_source]
  apply Measure.map_congr
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (Quenched.gaussian_partial_ae _ (bulk_summable _ B.ortho))] with z hz
  have he' : field id (bulk B.e) z.2 = _ := hz.limUnder_eq
  simp only [Function.comp_apply,addGaussian,Prod.map,FixedBoundary.observe,he',
    field_scale id (bulk B.e) z.2 hz]

theorem measurable_pair (n : ℕ) (p q : ℝ) :
    Measurable (coupledPair (A := Perimeter) B n p q) := by
  exact ((measurable_fst.comp measurable_fst).add
    ((measurable_spliceField B n p q).comp measurable_snd)).prodMk (measurable_snd.comp measurable_fst)

def pairLaw (σ : Ensemble) (n : ℕ) (p q : ℝ) : Ensemble :=
  (σ.prod (gaussianLaw B.e)).map (measurable_pair B n p q).aemeasurable

theorem pairLaw_eq (σ : Ensemble) (n : ℕ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (pairLaw B σ n p q).toMeasure =
      (σ.toMeasure.prod (mixed n p q)).map (FixedBoundary.observe (bulk B.e)) := by
  let f := fun z : DiskPair × H0 => (z.1.1 + z.2,z.1.2)
  have hf : Measurable f := by unfold f; fun_prop
  have he₁ := Measure.map_prod_map σ.toMeasure (gaussianLaw B.e).toMeasure
    measurable_id (measurable_spliceField B n p q)
  have he₂ := Measure.map_prod_map σ.toMeasure (mixed n p q)
    measurable_id (measurable_field id (bulk B.e))
  rw [Measure.map_id] at he₁ he₂
  have ht := mixed_coupling B n hp hq
  change (mixed n p q).map (field id (bulk B.e)) = _ at ht
  rw [ht,he₁] at he₂
  rw [pairLaw, ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod]
  change Measure.map (f ∘ Prod.map id (spliceField B n p q)) _ =
    Measure.map (f ∘ Prod.map id (field id (bulk B.e))) _
  rw [← Measure.map_map hf (measurable_id.prodMap (measurable_spliceField B n p q)),
    ← Measure.map_map hf (measurable_id.prodMap (measurable_field _ _)),he₂]

theorem weighted_jointLaw {det : (ℂ → ℝ) → ℝ} (hdet : PolyakovAlvarez det)
    {σ : Ensemble} (hσ : ∀ᵐ z ∂σ.toMeasure, WeakHarmonic z.1)
    (n : ℕ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (jointLaw B σ p).toMeasure.withDensity (perimeterWeight B det n p q) =
      (pairLaw B σ n p q).toMeasure := by
  let v := bulk B.e
  have ho : Measurable (FixedBoundary.observe (B := Perimeter) v) :=
    ((measurable_fst.comp measurable_fst).add
      ((measurable_field id v).comp measurable_snd)).prodMk (measurable_snd.comp measurable_fst)
  have hw : perimeterWeight (A := Perimeter) B det n p q =
      cutoff n p q ∘ coords B.e ∘ Prod.fst := by
    funext z
    rw [perimeterWeight,hdet.bulk]
    simp only [Function.comp_apply,cutoff,Gaussian.scalar_likelihood]
  have hm : Measurable (cutoff n p q ∘ coords B.e ∘ (Prod.fst : DiskPair → H0)) :=
    (cutoff_measurable n p q).comp ((measurable_coords B.e).comp measurable_fst)
  rw [jointLaw_eq _ _ hp,pairLaw_eq _ _ _ hp hq,hw,map_density_comp _ ho hm]
  have hr : ∀ᵐ x ∂source p, coords B.e (field id v x) = x :=
    FixedBoundary.recover_bulk v (bulk_summable _ B.ortho) (fun j => coefficient (B.e j))
      (probes _ B.ortho).bulk_v hp
  have he : ((cutoff n p q ∘ coords B.e ∘ Prod.fst) ∘ FixedBoundary.observe v)
      =ᵐ[σ.toMeasure.prod (source p)] (fun z => cutoff n p q z.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hσ,
      Measure.quasiMeasurePreserving_snd.ae hr] with z hz hx
    apply congrArg (cutoff n p q)
    funext i
    change coefficient (B.e i) (z.1.1 + field id v z.2) = z.2 i
    rw [map_add,(weakHarmonic_iff _).mp hz,zero_add]
    exact congrFun hx i
  rw [withDensity_congr_ae he,← prod_withDensity_right (cutoff_measurable n p q),
    weighted_sequence hp hq]

theorem projection_G_ae :
    ∀ᵐ g ∂(gaussianLaw B.e).toMeasure, Tendsto (fun n => projection B.e n g) atTop (𝓝 g) := by
  have hz : ∀ᵐ _ ∂(gaussianLaw B.e).toMeasure, WeakHarmonic 0 :=
    ae_of_all _ fun _ _ => map_zero _
  have h := projection_recovery B.e B.ortho 1 (G := id) (H := fun _ => 0)
    (MeasurePreserving.id _) hz
  simpa using h.1

theorem coupledPair_limit (σ : Ensemble) (p q : ℝ) :
    ∀ᵐ z ∂σ.toMeasure.prod (gaussianLaw B.e).toMeasure,
      Tendsto (fun n => coupledPair B n p q z) atTop (𝓝 (addGaussian q z)) := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (projection_G_ae B)] with z hz
  have h := (hz.const_smul (1/q)).add ((tendsto_const_nhds (x := z.2) |>.sub hz).const_smul (1/p))
  rw [sub_self,smul_zero,add_zero] at h
  exact (tendsto_const_nhds.add h).prodMk_nhds tendsto_const_nhds

theorem pairLaw_limit (σ : Ensemble) (p q : ℝ) :
    Tendsto (fun n => pairLaw B σ n p q) atTop (𝓝 (jointLaw B σ q)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  simp only [pairLaw,jointLaw,ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod,
    integral_map (measurable_pair B _ p q).aemeasurable f.continuous.aestronglyMeasurable,
    integral_map (continuous_addGaussian q).measurable.aemeasurable f.continuous.aestronglyMeasurable]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun n => (f.continuous.measurable.comp (measurable_pair B n p q)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun z => f.norm_coe_le_norm _) ?_
  filter_upwards [coupledPair_limit B σ p q] with z hz
  exact (f.continuous.tendsto _).comp hz

/-- The joint law in Proposition 4.1 and Theorem 1.8(i) for a disk
specified by its independent split in the three-point chart. -/
theorem fixed_perimeter {det : (ℂ → ℝ) → ℝ} (hdet : PolyakovAlvarez det)
    {ρ : Ensemble} (hρ : ∀ᵐ z ∂ρ.toMeasure, WeakHarmonic z.1)
    (β : ℝ) (L : ℝ≥0) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    let P := fun n => pairLaw B (scaled ρ β L) n p q
    (∀ n, (P n).toMeasure = (qDisk B ρ p β L).toMeasure.withDensity
      (perimeterWeight B det n p q)) ∧
    (∀ n, (P n).toMeasure.map Prod.snd =
      ρ.toMeasure.map (dilate L ∘ Prod.snd)) ∧
    Tendsto P atTop (𝓝 (qDisk B ρ q β L)) := by
  dsimp only
  refine ⟨fun n => (weighted_jointLaw B hdet (scaled_harmonic hρ β L) n hp hq).symm,
    fun n => ?_,pairLaw_limit _ _ _ _⟩
  rw [pairLaw,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,
    Measure.map_map measurable_snd (measurable_pair _ _ _ _)]
  change (((scaled ρ β L).toMeasure.prod (gaussianLaw B.e).toMeasure).map
    (Prod.snd ∘ Prod.fst)) = _
  rw [← Measure.map_map measurable_snd measurable_fst,Measure.map_fst_prod,measure_univ,one_smul,
    scaled,ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_snd (background_continuous β L).measurable]
  rfl

def liouvillePair (q : ℝ) (z : DiskPair) : DiskPair := (q • z.1,z.2)

def supercritical (q : ℝ) (L : ℝ≥0) (z : DiskPair × H0 × H0) : DiskPair :=
  ((q/2) • ((z.2.2 + z.1.1) + Real.log L • oneImage) +
     (Real.sqrt (4-q^2)/2) • z.2.1, dilate L z.1.2)

theorem rotate_G {q : ℝ} (hq : 0 < q) (hq' : q ≤ 2) :
    let μ := (gaussianLaw B.e).toMeasure
    (μ.prod μ).map (fun z => (q/2) • z.2 + (Real.sqrt (4-q^2)/2) • z.1) = μ := by
  change (((source 1).map (field id (bulk B.e))).prod
    ((source 1).map (field id (bulk B.e)))).map _ = (source 1).map (field id (bulk B.e))
  have hm := measurable_field id (bulk B.e)
  rw [Measure.map_prod_map _ _ hm hm, Measure.map_map (by fun_prop) (hm.prodMap hm),
    standard_source]
  exact Rotation.supercritical_rotation _ (bulk_summable B.e B.ortho) hq hq'

/-- Proposition 3.5, the rotation identity in the fixed chart. In the independent
pair of GFFs the second field is the bulk part of the critical disk. -/
theorem supercritical_disk (ρ : Ensemble) (L : ℝ≥0) {q : ℝ} (hq : 0 < q) (hq' : q ≤ 2) :
    let μ := (gaussianLaw B.e).toMeasure
    (qDisk B ρ q 2 L).toMeasure.map (liouvillePair q) =
      (ρ.toMeasure.prod (μ.prod μ)).map (supercritical q L) := by
  intro μ
  let R := fun z : H0 × H0 => (q/2) • z.2 + (Real.sqrt (4-q^2)/2) • z.1
  have hm : Measurable R := by unfold R; fun_prop
  have hL : Measurable (liouvillePair q) := by unfold liouvillePair; fun_prop
  have hr : (μ.prod μ).map R = μ := rotate_G B hq hq'
  have he := Measure.map_prod_map ρ.toMeasure (μ.prod μ) (background_continuous 2 L).measurable hm
  rw [hr] at he
  rw [qDisk,jointLaw,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,
    scaled,ProbabilityMeasure.toMeasure_map,he,Measure.map_map
      (continuous_addGaussian _).measurable ((background_continuous _ _).measurable.prodMap hm),
    Measure.map_map hL ((continuous_addGaussian _).measurable.comp
      ((background_continuous _ _).measurable.prodMap hm))]
  congr 1
  funext z
  simp only [Function.comp_apply,Prod.map,supercritical,liouvillePair,addGaussian,background,
    ModeChange.boundaryCharge]
  rw [smul_add,smul_smul q (1/q),mul_one_div,div_self hq.ne',one_smul]
  unfold R
  norm_num
  module

end
end DiskDet.Sobolev
