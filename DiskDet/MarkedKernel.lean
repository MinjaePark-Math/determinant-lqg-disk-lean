import DiskDet.MarkedTarget
import DiskDet.ThreePointEnsemble
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Measurable sampling from the varying boundary length in Lemma B.2. -/

open MeasureTheory ProbabilityTheory Complex Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.MarkedChart
open Sobolev MobiusChart UniformEmbedding
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

/-- The two circle subtypes used for lengths and for the chart action. -/
def rimEquiv : BoundaryPoint ≃ᵐ Boundary where
  toFun x := ⟨x.val, by simpa only [Metric.mem_sphere,dist_zero_right] using x.property⟩
  invFun x := ⟨x.val, by simpa only [Metric.mem_sphere,dist_zero_right] using x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by apply Measurable.subtype_mk; exact measurable_subtype_coe
  measurable_invFun := by apply Measurable.subtype_mk; exact measurable_subtype_coe

open Change.ThreePoint in
theorem underlying_meas : Measurable underlying := by
  have hc (s : Set BoundaryPoint) (hs : IsClosed s) :
      Measurable (fun p : Perimeter => underlying p s) := by
    apply UpperSemicontinuous.measurable
    apply upperSemicontinuous_iff_limsup_le.mpr
    intro p
    exact FiniteMeasure.limsup_measure_closed_le_of_tendsto
      (tendsto_id (α := FiniteMeasure BoundaryPoint) (x := 𝓝 (show FiniteMeasure BoundaryPoint from p))) hs
  exact @Measurable.measure_of_isPiSystem Perimeter BoundaryPoint _ _ underlying
    (fun p => (show FiniteMeasure BoundaryPoint from p).property) _
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed)
    isPiSystem_isClosed hc (hc _ isClosed_univ)

def rimLength (p : Perimeter) : Measure Boundary :=
  (Change.ThreePoint.underlying p).map rimEquiv

instance rimLength_finite (p : Perimeter) : IsFiniteMeasure (rimLength p) := by
  letI : IsFiniteMeasure (Change.ThreePoint.underlying p) :=
    (show FiniteMeasure BoundaryPoint from p).property
  unfold rimLength
  infer_instance

theorem rimLength_meas : Measurable rimLength :=
  (Measure.measurable_map _ rimEquiv.measurable).comp underlying_meas

theorem rimLength_mass (p : Perimeter) :
    rimLength p univ = Change.ThreePoint.underlying p univ := by
  rw [rimLength,Measure.map_apply rimEquiv.measurable MeasurableSet.univ,preimage_univ]

theorem rimLength_diffuse (p : Perimeter) [NoAtoms (Change.ThreePoint.underlying p)] :
    NoAtoms (rimLength p) := by
  constructor
  intro w
  rw [rimLength,Measure.map_apply rimEquiv.measurable (measurableSet_singleton _)]
  have he : rimEquiv ⁻¹' {w} = {rimEquiv.symm w} := by
    ext u
    exact rimEquiv.toEquiv.apply_eq_iff_eq_symm_apply
  rw [he,measure_singleton]

/-- A single normalized draw is a subprobability kernel, zero at zero mass. -/
def oneDraw : Kernel (Measure Boundary) Boundary where
  toFun := normalized
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    exact (Measure.measurable_coe MeasurableSet.univ).inv.mul (Measure.measurable_coe hs)

instance : IsFiniteKernel oneDraw :=
  ⟨1,ENNReal.one_lt_top,fun ν => ENNReal.inv_mul_le_one (ν univ)⟩

theorem iid_eq (ν : Measure Boundary) :
    iid ν = (oneDraw ×ₖ (oneDraw ×ₖ oneDraw)) ν := by
  rw [Kernel.prod_apply,Kernel.prod_apply]
  rfl

theorem iid_meas : Measurable iid := by
  rw [funext iid_eq]
  exact Kernel.measurable _

theorem iid_bound (ν : Measure Boundary) : iid ν univ ≤ 1 := by
  have hv : oneDraw ν univ ≤ 1 := ENNReal.inv_mul_le_one _
  rw [iid_eq,Kernel.prod_apply,Kernel.prod_apply,← univ_prod_univ,Measure.prod_prod,
    ← univ_prod_univ (α := Boundary) (β := Boundary),Measure.prod_prod]
  exact mul_le_one' hv (mul_le_one' hv hv)

def markKernel : Kernel DiskPair Marks where
  toFun z := iid (rimLength z.2)
  measurable' := iid_meas.comp (rimLength_meas.comp measurable_snd)

instance : IsFiniteKernel markKernel := ⟨1,ENNReal.one_lt_top,fun z => iid_bound (rimLength z.2)⟩

/-- Moving a varying finite length by a varying chart is jointly measurable.
The total mass need not have a uniform bound. -/
theorem moveLength_meas :
    Measurable (fun z : Perimeter × Chart => (rimLength z.1).map z.2.move) := by
  let K : Kernel (Perimeter × Chart) Boundary :=
    ⟨fun z => rimLength z.1,rimLength_meas.comp measurable_fst⟩
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hm : Measurable (fun w : (Perimeter × Chart) × Boundary => w.1.2.move w.2) :=
    cont_boundary.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have he (z : Perimeter × Chart) :
      (rimLength z.1).map z.2.move s = K z (Prod.mk z ⁻¹'
        ((fun w : (Perimeter × Chart) × Boundary => w.1.2.move w.2) ⁻¹' s)) :=
    Measure.map_apply z.2.cont_move.measurable hs
  simp_rw [he]
  exact Kernel.measurable_kernel_prodMk_left_of_finite (hm hs)
    (fun z => rimLength_finite z.1)

abbrev Pair := H0 × Measure Boundary

def moved (z : DiskPair) (c : Chart) : Pair :=
  (Chart.change z.1 c,(rimLength z.2).map c.move)

theorem moved_meas : Measurable (Function.uncurry moved) :=
  (Chart.measurable_change.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
    (moveLength_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

def rooted (v : DiskPair × Marks) : Pair :=
  moved v.1 (between target (order target v.2))

theorem rooted_meas : Measurable rooted := by
  have hb : Measurable (fun v : DiskPair × Marks => between target (order target v.2)) :=
    measurable_between.comp
      ((measurable_const (a := target)).prodMk ((order_meas target).comp measurable_snd))
  have h := moved_meas.comp (measurable_fst.prodMk hb)
  exact h

def markedTest (F : Observation → ℝ≥0∞) (z : Pair) : ℝ≥0∞ :=
  ∫⁻ w, F (z.1,z.2,marks (order target w)) ∂iid z.2

theorem markedTest_meas {F : Observation → ℝ≥0∞} (hF : Measurable F) :
    Measurable (markedTest F) := by
  let K : Kernel Pair Marks := ⟨fun z => iid z.2,iid_meas.comp measurable_snd⟩
  letI : IsFiniteKernel K := ⟨1,ENNReal.one_lt_top,fun z => iid_bound z.2⟩
  have hm : Measurable (fun v : Pair × Marks => F (v.1.1,v.1.2,marks (order target v.2))) :=
    hF.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk
        (cont_marks.measurable.comp ((order_meas target).comp measurable_snd))))
  exact hm.lintegral_kernel_prod_right' (κ := K)

/-- Evaluate a marked test after putting the sampled triple at the three
roots of unity, then changing the chart by the Haar variable. -/
def rootedAt (v : DiskPair × Marks) (c : Chart) : Observation :=
  observeAt (rooted v).1 (rooted v).2 (marks target) c

theorem rootedAt_meas : Measurable (Function.uncurry rootedAt) := by
  have hb : Measurable (fun v : (DiskPair × Marks) × Chart =>
      between target (order target v.1.2) * v.2) :=
    (measurable_between.comp ((measurable_const (a := target)).prodMk
      ((order_meas target).comp (measurable_snd.comp measurable_fst)))).mul measurable_snd
  have hm := moved_meas.comp ((measurable_fst.comp measurable_fst).prodMk hb)
  have ht : Measurable (fun v : (DiskPair × Marks) × Chart =>
      transport (between target (order target v.1.2) * v.2) (marks (order target v.1.2))) :=
    cont_transport.measurable.comp (hb.prodMk
      (cont_marks.measurable.comp ((order_meas target).comp (measurable_snd.comp measurable_fst))))
  change Measurable (fun v : (DiskPair × Marks) × Chart =>
    observeAt (recenter v.1.1.1 (rimLength v.1.1.2) (order target v.1.2) target).1
      (recenter v.1.1.1 (rimLength v.1.1.2) (order target v.1.2) target).2 (marks target) v.2)
  simp_rw [at_recenter]
  exact hm.fst.prodMk (hm.snd.prodMk ht)

open scoped ProbabilityTheory

/-- Diffuseness and positive length are needed only on a set of full law. -/
def diffuse (ρ : Measure DiskPair) : Prop :=
  ∀ᵐ z ∂ρ, NoAtoms (Change.ThreePoint.underlying z.2) ∧ Change.ThreePoint.underlying z.2 ≠ 0


theorem markKernel_probability (z : DiskPair) (hz : Change.ThreePoint.underlying z.2 ≠ 0) :
    IsProbabilityMeasure (markKernel z) := by
  have hν : rimLength z.2 ≠ 0 :=
    (Measure.map_ne_zero_iff rimEquiv.measurable.aemeasurable).mpr hz
  letI := prob_normalized (rimLength z.2) hν
  change IsProbabilityMeasure (iid (rimLength z.2))
  unfold iid
  infer_instance

theorem marked_probability (ρ : Measure DiskPair) [IsProbabilityMeasure ρ] (hρ : diffuse ρ) :
    IsProbabilityMeasure (ρ ⊗ₘ markKernel) := by
  constructor
  rw [Measure.compProd_apply MeasurableSet.univ]
  have he : (fun z => markKernel z (Prod.mk z ⁻¹' univ)) =ᵐ[ρ] fun _ => (1 : ℝ≥0∞) := by
    filter_upwards [hρ] with z hz
    rw [preimage_univ]
    exact (markKernel_probability z hz.2).measure_univ
  rw [lintegral_congr_ae he]
  simp

variable (M : Measure Chart) [M.IsHaarMeasure]

theorem integrated_three_point_haar (ρ : Measure DiskPair) [SFinite ρ]
    (hρ : diffuse ρ) {F : Observation → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ c, ∫⁻ z, markedTest F (moved z c) ∂ρ ∂M) =
      ∫⁻ c, ∫⁻ v, F (rootedAt v c) ∂(ρ ⊗ₘ markKernel) ∂M := by
  have hl := (markedTest_meas hF).comp (moved_meas.comp measurable_swap)
  have hr := hF.comp (rootedAt_meas.comp measurable_swap)
  have h₁ := lintegral_lintegral_swap (μ := M) (ν := ρ)
    (f := fun c z => markedTest F (moved z c)) hl.aemeasurable
  have h₂ := lintegral_lintegral_swap (μ := M) (ν := ρ ⊗ₘ markKernel)
    (f := fun c v => F (rootedAt v c)) hr.aemeasurable
  have h₃ := Measure.lintegral_compProd (μ := ρ) (κ := markKernel)
    (f := fun v => ∫⁻ c, F (rootedAt v c) ∂M)
    ((hF.comp rootedAt_meas).lintegral_prod_right' (ν := M))
  refine h₁.trans (Eq.trans ?_ (h₂.trans h₃).symm)
  apply lintegral_congr_ae
  filter_upwards [hρ] with z hz
  letI := hz.1
  letI := rimLength_diffuse z.2
  have hν : rimLength z.2 ≠ 0 :=
    (Measure.map_ne_zero_iff rimEquiv.measurable.aemeasurable).mpr hz.2
  exact three_point_haar M z.1 (rimLength z.2) hν hF

/-- Given the unmarked field-and-length identity, the same perimeter measure
works for the ordered marked law. No equality of disk models is assumed here. -/
theorem lift_embedding (Λ : Measure Pair) (P : Measure ℝ) (D : ℝ → Ensemble)
    (hD : ∀ᵐ l ∂P, diffuse (D l).toMeasure)
    (h : ∀ G : Pair → ℝ≥0∞, Measurable G →
      (∫⁻ z, G z ∂Λ) = ∫⁻ l, ∫⁻ c, ∫⁻ z, G (moved z c) ∂(D l).toMeasure ∂M ∂P)
    {F : Observation → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, markedTest F z ∂Λ) =
      ∫⁻ l, ∫⁻ c, ∫⁻ v, F (rootedAt v c) ∂((D l).toMeasure ⊗ₘ markKernel) ∂M ∂P := by
  rw [h _ (markedTest_meas hF)]
  apply lintegral_congr_ae
  filter_upwards [hD] with l hl
  exact integrated_three_point_haar M _ hl hF

end DiskDet.MarkedChart
