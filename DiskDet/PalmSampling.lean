import DiskDet.RootPotential
import DiskDet.PerimeterMarking

/-! ## RootedKernel -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdRootedKernel : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountRootedKernel : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

open scoped BoundedContinuousFunction
local instance compactRootedKernel : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1

/-! The field and its measure under one boundary insertion. -/
section
variable {X₀ E : Type*} [MeasurableSpace X₀] [StandardBorelSpace X₀] [MeasurableSpace E]
    {P Q : Measure X₀} {f g : X₀ → B × Ω} {X Y : X₀ → E} {A : Set X₀}

theorem joint_image_le (hf : Measurable f) (hg : Measurable g)
    (hx : Measurable X) (hy : Measurable Y) (he : P.map f = Q.map g)
    (ha : MeasurableSet A) (hp : ∀ᵐ x ∂P, x ∈ A)
    (hq : ∀ᵐ x ∂Q, x ∈ A)
    (hc : ∀ x ∈ A, ∀ y ∈ A, f x = g y → X x = Y y)
    {s : Set E} (hs : MeasurableSet s) : P.map X s ≤ Q.map Y s := by
  have h : Disjoint (f '' (A ∩ X ⁻¹' s)) (g '' (A ∩ Y ⁻¹' sᶜ)) := by
    rw [disjoint_left]
    rintro _ ⟨x,⟨h₁,h₂⟩,rfl⟩ ⟨y,⟨h₃,h₄⟩,h₅⟩
    exact h₄ ((hc x h₁ y h₃ h₅.symm) ▸ (show X x ∈ s from h₂) : Y y ∈ s)
  obtain ⟨U,hu,hd,hm⟩ := ((ha.inter (hx hs)).analyticSet_image hf).measurablySeparable
    ((ha.inter (hy hs.compl)).analyticSet_image hg) h
  rw [Measure.map_apply hx hs,Measure.map_apply hy hs]
  calc
    _ ≤ P (f ⁻¹' U) := by
      apply measure_mono_ae
      filter_upwards [hp] with x h₁ h₂ using hu ⟨x,⟨h₁,h₂⟩,rfl⟩
    _ = Q (g ⁻¹' U) := by rw [← Measure.map_apply hf hm,he,Measure.map_apply hg hm]
    _ ≤ _ := by
      apply measure_mono_ae
      filter_upwards [hq] with y h₁ h₂
      by_contra hn
      exact disjoint_left.mp hd ⟨y,⟨h₁,hn⟩,rfl⟩ h₂


theorem joint_image_equal (hf : Measurable f) (hg : Measurable g)
    (hx : Measurable X) (hy : Measurable Y) (he : P.map f = Q.map g)
    (ha : MeasurableSet A) (hp : ∀ᵐ x ∂P, x ∈ A) (hq : ∀ᵐ x ∂Q, x ∈ A)
    (hc : ∀ x ∈ A, ∀ y ∈ A, f x = g y → X x = Y y) :
    P.map X = Q.map Y := by
  ext1 s hs
  exact le_antisymm (joint_image_le hf hg hx hy he ha hp hq hc hs)
    (joint_image_le hg hf hy hx he.symm ha hq hp (fun y k x l e => (hc x l y k e.symm).symm) hs)

end

def addRoot (a : ℝ) (p : B × Ω) : B × Ω :=
  (p.1,fun i => p.2 i + a/2 * K (allRays.z i p.1) (ray 1 p.1))

theorem addRoot_meas (a : ℝ) : Measurable (addRoot a) := by
  refine measurable_fst.prodMk (measurable_pi_lambda _ fun i => ?_)
  have := allRays.cont i
  unfold K ray
  fun_prop

def insertRoot (a : ℝ) (w : B) (μ : Measure B) :=
  μ.withDensity fun z => ENNReal.ofReal (kernel a 1 (w,z))

theorem insertRoot_meas (a : ℝ) {X : Type*} [MeasurableSpace X] {M : X → FiniteMeasure B}
    (hM : Measurable M) {W : X → B} (hW : Measurable W) :
    Measurable (fun x => insertRoot a (W x) (M x : Measure B)) := by
  let κ : Kernel X B := ⟨fun x => M x,measurable_subtype_coe.comp hM⟩
  have hm : Measurable (fun x => (M x : Measure B).map (Prod.mk x)) := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp_rw [Measure.map_apply measurable_prodMk_left hs]
    exact Kernel.measurable_kernel_prodMk_left_of_finite (κ := κ) hs (fun x => (M x).property)
  apply Measure.measurable_of_measurable_coe
  intro s hs
  let F := fun p : X × B => ENNReal.ofReal (kernel a 1 (W p.1,p.2))
  have hf : Measurable F :=
    ((measurable_kernel a 1).comp ((hW.comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal
  have h := (Measure.measurable_lintegral (hf.indicator (measurable_snd hs))).comp hm
  simp only [Function.comp_def,lintegral_map (hf.indicator (measurable_snd hs)) measurable_prodMk_left] at h
  have he (x : X) : insertRoot a (W x) (M x) s =
      ∫⁻ z, (Prod.snd ⁻¹' s).indicator F (x,z) ∂(M x : Measure B) := by
    rw [insertRoot,withDensity_apply _ hs,← lintegral_indicator hs]
    apply lintegral_congr
    intro z
    by_cases hzs : z ∈ s
    · rw [indicator_of_mem hzs,indicator_of_mem (show (x,z) ∈ Prod.snd ⁻¹' s from hzs)]
    · rw [indicator_of_notMem hzs,indicator_of_notMem (show (x,z) ∉ Prod.snd ⁻¹' s from hzs)]
  simp_rw [he]
  exact h

theorem insertRoot_cancel {a : ℝ} (ha : 0 < a) (w : B) (μ : Measure B) [NoAtoms μ] :
    insertRoot a w (μ.withDensity (fun z => (eraseTest ha w 1 z : ℝ≥0∞))) = μ := by
  have hm : Measurable (fun z => ENNReal.ofReal (kernel a 1 (w,z))) :=
    ((measurable_kernel a 1).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [insertRoot,← withDensity_mul _ (eraseTest ha w 1).continuous.measurable.coe_nnreal_ennreal hm]
  refine (withDensity_congr_ae (g := fun _ => 1) ?_).trans (by simp)
  have hw : ∀ᵐ z ∂μ, z ≠ w := by simp [ae_iff]
  filter_upwards [hw] with z hz
  have hn : 0 < ‖z.val - ((1:ℝ):ℂ)*w.val‖ := by
    simpa using norm_sub_pos_iff.mpr (mt Subtype.ext hz)
  rw [Pi.mul_apply,← ENNReal.ofReal_coe_nnreal,erase_at ha w z 1 hn,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,kernel,← Real.exp_add,
    neg_mul,add_neg_cancel,Real.exp_zero,ENNReal.ofReal_one]

end DiskDet.TripleAction

end
end

/-! ## RootedMeasureLaw -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdRootedMeasure : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountRootedMeasure : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

open scoped BoundedContinuousFunction
local instance compactRootedMeasure : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1

/-! Joint single-root identity with the entire random measure and a
countable determining family of interior field observations. -/

theorem root_fst {μ : Ω → FiniteMeasure B} (hm : Measurable μ)
    {s : Set Ω} (hs : MeasurableSet s) (h : Pstd s = 0) :
    ∀ᵐ p ∂rootJoint μ, p.1 ∉ s := by
  rw [ae_iff]
  simp only [not_not]
  change rootJoint μ (Prod.fst ⁻¹' s) = 0
  rw [rootJoint,Measure.bind_apply (measurable_fst hs) (root_kernel_meas hm).aemeasurable]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with x hx
  rw [Measure.map_apply measurable_prodMk_left (measurable_fst hs)]
  simp [preimage,hx]

variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

def atRoot (p : Ω × B) := (allRays.seen p, (sub_limit ha hb p.1 : Measure B))

def withRoot (p : Ω × B) :=
  (addRoot a (allRays.seen p),insertRoot a p.2 (sub_limit ha hb p.1))

theorem atRoot_meas : Measurable (atRoot ha hb) :=
  allRays.seen_meas.prodMk ((sub_limit_meas ha hb).comp measurable_fst)

theorem withRoot_meas : Measurable (withRoot ha hb) :=
  ((addRoot_meas a).comp allRays.seen_meas).prodMk
    (insertRoot_meas a ((sub_measurable_limit ha hb).comp measurable_fst) measurable_snd)

theorem single_root_law :
    (rootJoint (sub_limit ha hb)).map (atRoot ha hb) =
      ((Pstd).prod mCircle).map (withRoot ha hb) := by
  have ht (n) : radiusAt n ∈ Irad := ⟨r_nonneg n,r_lt n⟩
  obtain ⟨k,hk,hconv⟩ := sub_converges ha hb radiusAt ht radius_limit id strictMono_id
  let M := sub_limit ha hb
  let good := fun x => x ∉ exceptional ∧ recover a k x (M x) ∧ NoAtoms (M x : Measure B)
  have hg : ∀ᵐ x ∂Pstd, good x := regular_ae.and (hconv.and (sub_atomless ha hb))
  obtain ⟨N,hN,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hg)
  have hG (x) (hx : x ∉ N) : good x := by_contra fun h => hx (hN h)
  let A := {p : Ω × B | p.1 ∉ N}
  have hA : MeasurableSet A := measurable_fst hm.compl
  refine joint_image_equal (allRays.cleared_meas a 1) allRays.seen_meas
    (atRoot_meas ha hb) (withRoot_meas ha hb) (allRays.rooted_law ha hb) hA
    (root_fst (sub_measurable_limit ha hb) hm hz)
    ((Measure.quasiMeasurePreserving_fst (ν := mCircle)).ae
      (measure_eq_zero_iff_ae_notMem.mp hz)) ?_
  rintro ⟨x,z⟩ hx ⟨y,w⟩ hy he
  have hw : z = w := congrArg Prod.fst he
  subst z
  obtain ⟨hxr,hxc,hxn⟩ := hG x hx
  obtain ⟨hyr,hyc,_⟩ := hG y hy
  refine Prod.ext ?_ ?_
  · change allRays.seen (x,w) = addRoot a (allRays.seen (y,w))
    rw [← he]
    simp [Probes.seen,Probes.cleared,addRoot]
  · change (M x : Measure B) = insertRoot a w (M y)
    rw [erase_limit ha hxr hyr w he hk hxc hyc,insertRoot_cancel ha]

theorem single_root_formula {F : (B × Ω) × Measure B → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, ∫⁻ w, F (atRoot ha hb (x,w)) ∂(sub_limit ha hb x : Measure B) ∂Pstd) =
      ∫⁻ w, ∫⁻ x, F (withRoot ha hb (x,w)) ∂Pstd ∂mCircle := by
  have h := congrArg (fun μ => ∫⁻ p, F p ∂μ) (single_root_law ha hb)
  dsimp only at h
  rw [lintegral_map hf (atRoot_meas ha hb),lintegral_map hf (withRoot_meas ha hb),
    root_joint_int (F := fun p => F (atRoot ha hb p)) (sub_measurable_limit ha hb)
      (hf.comp (atRoot_meas ha hb)),
    lintegral_prod_symm (fun p => F (withRoot ha hb p)) (hf.comp (withRoot_meas ha hb)).aemeasurable] at h
  exact h

end DiskDet.TripleAction

end
end

/-! ## PalmIteration -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass
set_option maxHeartbeats 480000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local instance bCountRootedMeasureLaw : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

/-! A measurable integral operator on records of field readings and length.
Only the extension outside finite measures is assigned a default value.
All uses on the Palm laws below are proved to have finite measure. -/

open Classical in
def finPart (μ : Measure B) := if μ univ = ∞ then (0 : Measure B) else μ

theorem finPart_meas : Measurable finPart :=
  Measurable.ite ((Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton ∞))
    measurable_const measurable_id

theorem finPart_eq (μ : Measure B) [IsFiniteMeasure μ] : finPart μ = μ := by
  rw [finPart,if_neg (measure_ne_top _ _)]

theorem integrate_meas {X : Type*} [MeasurableSpace X] {μ : X → Measure B}
    (hm : Measurable μ) {F : X × B → ℝ≥0∞} (hf : Measurable F) :
    Measurable (fun x => ∫⁻ z, F (x,z) ∂finPart (μ x)) := by
  let κ : Kernel X B := ⟨fun x => finPart (μ x),finPart_meas.comp hm⟩
  have hi (x) : IsFiniteMeasure (κ x) := by
    change IsFiniteMeasure (finPart (μ x))
    unfold finPart
    split
    · infer_instance
    next h => exact ⟨lt_top_iff_ne_top.mpr h⟩
  have hg : Measurable (fun x => (κ x).map (Prod.mk x)) := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp_rw [Measure.map_apply measurable_prodMk_left hs]
    exact Kernel.measurable_kernel_prodMk_left_of_finite (κ := κ) hs hi
  simpa only [Function.comp_def,lintegral_map hf measurable_prodMk_left] using
    (Measure.measurable_lintegral hf).comp hg

def factor (a : ℝ) (w z : B) := ENNReal.ofReal (kernel a 1 (w,z))

theorem factor_meas (a : ℝ) (w : B) : Measurable (factor a w) :=
  ((measurable_kernel a 1).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal

theorem factor_finite (a : ℝ) (w z : B) : factor a w z ≠ ∞ := ENNReal.ofReal_ne_top

theorem factor_pos (a : ℝ) (w z : B) : 0 < factor a w z :=
  ENNReal.ofReal_pos.mpr (Real.exp_pos _)

def push (a : ℝ) (w : B) (p : R) : R :=
  ((addRoot a (w,p.1)).2,insertRoot a w p.2)

theorem push_meas (a : ℝ) (w : B) : Measurable (push a w) := by
  refine (measurable_snd.comp ((addRoot_meas a).comp
    (measurable_const.prodMk measurable_fst))).prodMk ?_
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp_rw [insertRoot,withDensity_apply _ hs,← lintegral_indicator hs]
  exact (Measure.measurable_lintegral ((factor_meas a w).indicator hs)).comp measurable_snd

variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

def record (x : Ω) : R :=
  ((allRays.seen (x,unitMark)).2,sub_limit ha hb x)

theorem record_meas : Measurable (record ha hb) :=
  (measurable_snd.comp (allRays.seen_meas.comp measurable_prodMk_right)).prodMk
    (sub_limit_meas ha hb)

theorem finite_push (w : B) :
    ∀ᵐ x ∂Pstd, IsFiniteMeasure (push a w (record ha hb x)).2 := by
  filter_upwards [single_mark_finite ha hb w] with x hx
  exact isFiniteMeasure_withDensity_ofReal hx.hasFiniteIntegral

theorem one {F : B × R → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, ∫⁻ w, F (w,record ha hb x) ∂(record ha hb x).2 ∂Pstd) =
      ∫⁻ w, ∫⁻ x, F (w,push a w (record ha hb x)) ∂Pstd ∂mCircle :=
  single_root_formula ha hb (F := fun p => F (p.1.1,p.1.2,p.2))
    (hf.comp (by fun_prop))

theorem one_more {F : B × B × R → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, ∫⁻ w, ∫⁻ z, F (w,z,record ha hb x) ∂(record ha hb x).2
      ∂(record ha hb x).2 ∂Pstd) =
    ∫⁻ w, ∫⁻ x, ∫⁻ z, factor a w z * F (w,z,push a w (record ha hb x))
      ∂(record ha hb x).2 ∂Pstd ∂mCircle := by
  let G := fun p : B × R => ∫⁻ z, F (p.1,z,p.2) ∂finPart p.2.2
  have hg : Measurable G := integrate_meas (μ := fun p : B × R => p.2.2)
    (by fun_prop) (F := fun p => F (p.1.1,p.2,p.1.2)) (hf.comp (by fun_prop))
  refine Eq.trans ?_ ((one ha hb hg).trans ?_)
  · apply lintegral_congr
    intro x
    apply lintegral_congr
    intro w
    haveI : IsFiniteMeasure (record ha hb x).2 := (sub_limit ha hb x).property
    simp only [G,finPart_eq]
  apply lintegral_congr
  intro w
  apply lintegral_congr_ae
  filter_upwards [finite_push ha hb w] with x hx
  unfold G
  rw [finPart_eq]
  exact lintegral_withDensity_eq_lintegral_mul _ (factor_meas a w)
    (g := fun z => F (w,z,push a w (record ha hb x))) (hf.comp (by fun_prop))

end DiskDet.TripleAction.Palm

end
end

/-! ## TriplePalm -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass
set_option maxHeartbeats 480000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local instance bCountPalmIteration : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

/-! Iteration for two and three labelled samples from the radial chaos.
The identities hold for nonnegative measurable tests without assuming
a second or third moment of the total mass. -/
variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

theorem two {F : B × B × R → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, ∫⁻ w, ∫⁻ z, F (w,z,record ha hb x) ∂(record ha hb x).2
      ∂(record ha hb x).2 ∂Pstd) =
    ∫⁻ w, ∫⁻ z, ∫⁻ x, factor a w z * F (w,z,push a w (push a z (record ha hb x)))
      ∂Pstd ∂mCircle ∂mCircle := by
  refine (one_more ha hb hf).trans (lintegral_congr fun w => ?_)
  exact one ha hb (F := fun p => factor a w p.1 * F (w,p.1,push a w p.2))
    (((factor_meas a w).comp measurable_fst).mul
      (hf.comp (measurable_const.prodMk (measurable_fst.prodMk ((push_meas a w).comp measurable_snd)))))

theorem first_of_three {F : B × B × B × R → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, ∫⁻ w, ∫⁻ z, ∫⁻ u, F (w,z,u,record ha hb x)
      ∂(record ha hb x).2 ∂(record ha hb x).2 ∂(record ha hb x).2 ∂Pstd) =
    ∫⁻ w, ∫⁻ x, ∫⁻ z, ∫⁻ u, factor a w z * (factor a w u * F (w,z,u,push a w (record ha hb x)))
      ∂(record ha hb x).2 ∂(record ha hb x).2 ∂Pstd ∂mCircle := by
  let G := fun p : B × B × R => ∫⁻ u, F (p.1,p.2.1,u,p.2.2) ∂finPart p.2.2.2
  have hg : Measurable G := integrate_meas (μ := fun p : B × B × R => p.2.2.2)
    (by fun_prop) (F := fun p => F (p.1.1,p.1.2.1,p.2,p.1.2.2)) (hf.comp (by fun_prop))
  refine Eq.trans ?_ ((one_more ha hb hg).trans ?_)
  · apply lintegral_congr
    intro x
    haveI : IsFiniteMeasure (record ha hb x).2 := (sub_limit ha hb x).property
    simp only [G,finPart_eq]
  apply lintegral_congr
  intro w
  apply lintegral_congr_ae
  filter_upwards [finite_push ha hb w] with x hx
  apply lintegral_congr
  intro z
  unfold G
  rw [finPart_eq,lintegral_const_mul' _ _ (factor_finite a w z)]
  exact congrArg (factor a w z * ·) (lintegral_withDensity_eq_lintegral_mul _
    (factor_meas a w) (g := fun u => F (w,z,u,push a w (record ha hb x))) (hf.comp (by fun_prop)))

def interaction (a : ℝ) (w z u : B) :=
  factor a w z * factor a w u * factor a z u

def triplePush (a : ℝ) (w z u : B) (p : R) :=
  push a w (push a z (push a u p))

theorem three {F : B × B × B × R → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, ∫⁻ w, ∫⁻ z, ∫⁻ u, F (w,z,u,record ha hb x)
      ∂(record ha hb x).2 ∂(record ha hb x).2 ∂(record ha hb x).2 ∂Pstd) =
    ∫⁻ w, ∫⁻ z, ∫⁻ u, interaction a w z u *
      (∫⁻ x, F (w,z,u,triplePush a w z u (record ha hb x)) ∂Pstd)
      ∂mCircle ∂mCircle ∂mCircle := by
  refine (first_of_three ha hb hf).trans (lintegral_congr fun w => ?_)
  let G := fun p : B × B × R =>
    factor a w p.1 * (factor a w p.2.1 * F (w,p.1,p.2.1,push a w p.2.2))
  have hg : Measurable G := ((factor_meas a w).comp measurable_fst).mul
    (((factor_meas a w).comp (measurable_fst.comp measurable_snd)).mul
      (hf.comp (measurable_const.prodMk (measurable_fst.prodMk
        ((measurable_fst.comp measurable_snd).prodMk
        ((push_meas a w).comp (measurable_snd.comp measurable_snd)))))))
  refine (two ha hb hg).trans (lintegral_congr fun z => lintegral_congr fun u => ?_)
  have hne : interaction a w z u ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (factor_finite _ _ _) (factor_finite _ _ _)) (factor_finite _ _ _)
  rw [← lintegral_const_mul' _ _ hne]
  apply lintegral_congr
  intro x
  simp only [G,interaction,triplePush]
  ac_rfl

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmNormalization -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass
set_option maxHeartbeats 480000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local instance bCountTriplePalm : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

/-! Independent labelled sampling from the unit perimeter. -/

def unitRecord (p : R) : R := (p.1, DiskDet.Boundary.unitPerimeter p.2)

theorem unitRecord_meas : Measurable unitRecord := by
  refine measurable_fst.prodMk ?_
  apply Measure.measurable_of_measurable_coe
  intro s hs
  exact ((Measure.measurable_coe MeasurableSet.univ).comp measurable_snd).inv.mul
    ((Measure.measurable_coe hs).comp measurable_snd)

def invCube (μ : Measure B) := ((μ univ)⁻¹)^3

theorem invCube_meas : Measurable invCube :=
  (Measure.measurable_coe MeasurableSet.univ).inv.pow_const _

theorem cube_test (μ : Measure B) (f : B → B → B → ℝ≥0∞) :
    (∫⁻ w, ∫⁻ z, ∫⁻ u, f w z u ∂DiskDet.Boundary.unitPerimeter μ
      ∂DiskDet.Boundary.unitPerimeter μ ∂DiskDet.Boundary.unitPerimeter μ) =
    ∫⁻ w, ∫⁻ z, ∫⁻ u, invCube μ * f w z u ∂μ ∂μ ∂μ := by
  by_cases h : μ univ = 0
  · have hm : μ = 0 := Measure.measure_univ_eq_zero.mp h
    simp [hm,DiskDet.Boundary.unitPerimeter]
  have hi := ENNReal.inv_ne_top.mpr h
  have hc : invCube μ ≠ ∞ := ENNReal.pow_ne_top hi
  simp_rw [DiskDet.Boundary.unitPerimeter,lintegral_smul_measure,smul_eq_mul,
    lintegral_const_mul' _ _ hc,lintegral_const_mul' _ _ hi]
  simp only [invCube,pow_succ,pow_zero,one_mul,mul_assoc]

variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

theorem normalized {F : B × B × B × R → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, ∫⁻ w, ∫⁻ z, ∫⁻ u, F (w,z,u,unitRecord (record ha hb x))
      ∂(unitRecord (record ha hb x)).2 ∂(unitRecord (record ha hb x)).2
      ∂(unitRecord (record ha hb x)).2 ∂Pstd) =
    ∫⁻ w, ∫⁻ z, ∫⁻ u, interaction a w z u *
      (∫⁻ x, invCube (triplePush a w z u (record ha hb x)).2 *
        F (w,z,u,unitRecord (triplePush a w z u (record ha hb x))) ∂Pstd)
        ∂mCircle ∂mCircle ∂mCircle := by
  let G := fun p : B × B × B × R => invCube p.2.2.2.2 *
    F (p.1,p.2.1,p.2.2.1,unitRecord p.2.2.2)
  have hg : Measurable G := by
    have := unitRecord_meas
    have := invCube_meas
    unfold G
    fun_prop
  refine Eq.trans (lintegral_congr fun x => ?_) (three ha hb hg)
  exact cube_test (record ha hb x).2 (fun w z u => F (w,z,u,unitRecord (record ha hb x)))

theorem normalization :
    (∫⁻ w, ∫⁻ z, ∫⁻ u, interaction a w z u *
      (∫⁻ x, invCube (triplePush a w z u (record ha hb x)).2 ∂Pstd)
        ∂mCircle ∂mCircle ∂mCircle) = 1 := by
  have H := normalized ha hb (F := fun _ => 1) measurable_const
  simp only [mul_one] at H
  rw [← H]
  haveI : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
  refine Eq.trans (lintegral_congr_ae ?_) (show (∫⁻ _ : Ω, (1:ℝ≥0∞) ∂Pstd) = 1 by simp)
  filter_upwards [sub_positive_open ha hb isOpen_univ (show (univ : Set B).Nonempty from
    ⟨unitMark,mem_univ _⟩)] with x hx
  haveI : IsFiniteMeasure (record ha hb x).2 := (sub_limit ha hb x).property
  haveI : IsProbabilityMeasure (unitRecord (record ha hb x)).2 := by
    constructor
    change (((record ha hb x).2 univ)⁻¹ • (record ha hb x).2) univ = _
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.inv_mul_cancel hx.ne' (measure_ne_top _ _)
  simp

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmRiesz -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass
set_option maxHeartbeats 480000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local instance bCountPalmNormalization : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

/-! The three deterministic singularities and the finite random perimeter
at any fixed, pairwise distinct, labelled triple. -/
local instance compactPalm : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1

def pair (a : ℝ) (w z : B) := kernel a 1 (w,z)
def product (a : ℝ) (w z u v : B) := pair a w v * (pair a z v * pair a u v)

theorem pair_meas (a : ℝ) (w : B) : Measurable (pair a w) :=
  (measurable_kernel a 1).comp (measurable_const.prodMk measurable_id)

theorem pair_cont (a : ℝ) {w v : B} (h : v ≠ w) : ContinuousAt (pair a w) v := by
  have hn : ‖v.val - w.val‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (mt Subtype.ext h))
  unfold pair kernel
  simp only [Complex.ofReal_one,one_mul]
  fun_prop (disch := exact hn)

theorem product_meas (a : ℝ) (w z u : B) : Measurable (product a w z u) :=
  (pair_meas _ _).mul ((pair_meas _ _).mul (pair_meas _ _))

theorem local_mul {μ : Measure B} {f g : B → ℝ} {v : B}
    (hi : Integrable f μ) (hm : Measurable g) (hg : ContinuousAt g v) :
    IntegrableAtFilter (fun p => f p * g p) (𝓝 v) μ := by
  let A := {p | ‖g p‖ < ‖g v‖ + 1}
  have ha : MeasurableSet A := measurableSet_lt hm.norm measurable_const
  refine ⟨A,hg.norm.eventually (gt_mem_nhds (lt_add_one _)),?_⟩
  apply (hi.norm.mul_const (‖g v‖ + 1)).restrict.mono'
    (hi.aestronglyMeasurable.mul hm.aestronglyMeasurable).restrict
  filter_upwards [ae_restrict_mem ha] with z hz
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_left (le_of_lt hz) (norm_nonneg _)

theorem integrable_product {a : ℝ} {μ : Measure B} [IsFiniteMeasure μ]
    {w z u : B} (hwz : w ≠ z) (hwu : w ≠ u) (hzu : z ≠ u)
    (hw : Integrable (pair a w) μ) (hz : Integrable (pair a z) μ)
    (hu : Integrable (pair a u) μ) : Integrable (product a w z u) μ := by
  have hl : LocallyIntegrable (product a w z u) μ := by
    intro v
    by_cases hvz : v = z
    · subst v
      rw [show product a w z u = fun v => pair a z v * (pair a w v * pair a u v) from
        funext fun v => mul_left_comm _ _ _]
      exact local_mul hz ((pair_meas _ _).mul (pair_meas _ _))
        ((pair_cont a hwz.symm).mul (pair_cont a hzu))
    by_cases hvu : v = u
    · subst v
      rw [show product a w z u = fun v => pair a u v * (pair a w v * pair a z v) from
        funext fun v => by unfold product; ring]
      exact local_mul hu ((pair_meas _ _).mul (pair_meas _ _))
        ((pair_cont a hwu.symm).mul (pair_cont a hzu.symm))
    exact local_mul hw ((pair_meas _ _).mul (pair_meas _ _))
      ((pair_cont a hvz).mul (pair_cont a hvu))
  simpa using hl.integrableOn_isCompact isCompact_univ

theorem product_density (a : ℝ) (w z u : B) (p : R) :
    (triplePush a w z u p).2 = p.2.withDensity (fun v => ENNReal.ofReal (product a w z u v)) := by
  change ((p.2.withDensity (factor a u)).withDensity (factor a z)).withDensity (factor a w) = _
  rw [← withDensity_mul _ (factor_meas _ _) (factor_meas _ _),
    ← withDensity_mul _ (factor_meas a u) (show Measurable (factor a z * factor a w) from (factor_meas a z).mul (factor_meas a w))]
  congr 1
  funext v
  simp only [Pi.mul_apply,factor,product,pair,kernel,ENNReal.ofReal_mul (Real.exp_pos _).le]
  ac_rfl

variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

theorem triple_finite {w z u : B} (hwz : w ≠ z) (hwu : w ≠ u) (hzu : z ≠ u) :
    ∀ᵐ x ∂Pstd, IsFiniteMeasure (triplePush a w z u (record ha hb x)).2 := by
  filter_upwards [single_mark_finite ha hb w,single_mark_finite ha hb z,single_mark_finite ha hb u]
    with x hw hz hu
  rw [product_density]
  exact isFiniteMeasure_withDensity_ofReal (integrable_product (a := a) hwz hwu hzu hw hz hu).hasFiniteIntegral

theorem triple_positive (w z u : B) :
    ∀ᵐ x ∂Pstd, 0 < (triplePush a w z u (record ha hb x)).2 univ := by
  filter_upwards [sub_positive_open ha hb isOpen_univ (show (univ : Set B).Nonempty from
    ⟨unitMark,mem_univ _⟩)] with x hx
  rw [product_density]
  have h : (record ha hb x).2 ≪ (record ha hb x).2.withDensity
      (fun v => ENNReal.ofReal (product a w z u v)) :=
    withDensity_absolutelyContinuous' (product_meas a w z u).ennreal_ofReal.aemeasurable
      (ae_of_all _ fun v => (ENNReal.ofReal_pos.mpr (by unfold product pair kernel; positivity)).ne')
  exact pos_iff_ne_zero.mpr fun he => hx.ne' (h he)

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmPerimeter -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass
set_option maxHeartbeats 480000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local instance bCountPalmRiesz : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology


/-! Three labelled marks and the zero mode for the radial chaos. -/
open PerimeterDraw ModeChange

def shift (a ℓ L : ℝ) := 2 / a * Real.log (L / ℓ)
def scaleWeight (a ℓ L : ℝ) := ENNReal.ofReal (2/a * ℓ ^ (4/a^2 - 2) * L ^ (1 - 4/a^2))
def mass (p : R) := p.2.real univ

variable {a : ℝ} (ha : 0 < a) (hb : a < 2)
include ha in
theorem inverse_length {ℓ : ℝ} (hℓ : 0 < ℓ) (c : ℝ) : shift a ℓ (stripLength ℓ a c) = c := by
  rw [shift,stripLength,mul_div_cancel_left₀ _ hℓ.ne',Real.log_exp]
  field_simp

include ha in
theorem three_change {ℓ : ℝ} (hℓ : 0 < ℓ) (F : ℝ → ℝ≥0∞) :
    (∫⁻ c : ℝ, ENNReal.ofReal (Real.exp ((3*a/2-boundaryCharge a)*c)) * F c) =
    ∫⁻ L : ℝ in Ioi 0, scaleWeight a ℓ L * F (shift a ℓ L) := by
  have h := strip_change hℓ ha (boundaryCharge a - a/2) (fun L => F (shift a ℓ L))
  rw [show a - (boundaryCharge a - a/2) = 3*a/2-boundaryCharge a by ring,
    show 2*(boundaryCharge a - a/2)/a = 4/a^2 by unfold boundaryCharge; field_simp; ring] at h
  simp only [inverse_length ha hℓ] at h
  exact h

def disintegrate (a : ℝ) (p : R) (F : ℝ → ℝ≥0∞) :=
  ∫⁻ L : ℝ in Ioi 0, scaleWeight a (mass p) L * F (shift a (mass p) L)

theorem perimeter_three {F : (B × B × B × R) × ℝ → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, ∫⁻ w, ∫⁻ z, ∫⁻ u, ∫⁻ c : ℝ, ENNReal.ofReal (Real.exp ((3*a/2-boundaryCharge a)*c)) *
      F ((w,z,u,record ha hb x),c) ∂volume ∂(record ha hb x).2 ∂(record ha hb x).2
      ∂(record ha hb x).2 ∂Pstd) =
    ∫⁻ w, ∫⁻ z, ∫⁻ u, interaction a w z u *
      (∫⁻ x, disintegrate a (triplePush a w z u (record ha hb x))
        (fun c => F ((w,z,u,triplePush a w z u (record ha hb x)),c)) ∂Pstd)
      ∂mCircle ∂mCircle ∂mCircle := by
  let G := fun p : B × B × B × R => ∫⁻ c : ℝ,
    ENNReal.ofReal (Real.exp ((3*a/2-boundaryCharge a)*c)) * F (p,c)
  have hg : Measurable G :=
    Measurable.lintegral_prod_right' (((measurable_const.mul measurable_snd).exp.ennreal_ofReal).mul hf)
  refine (three ha hb hg).trans (lintegral_congr fun w => lintegral_congr_ae ?_)
  have hn (v : B) : ∀ᵐ z ∂mCircle, v ≠ z := by simp [ae_iff]
  filter_upwards [hn w] with z hwz
  apply lintegral_congr_ae
  filter_upwards [hn w, hn z] with u hwu hzu
  refine congrArg (interaction a w z u * ·) (lintegral_congr_ae ?_)
  filter_upwards [triple_positive ha hb w z u,triple_finite ha hb hwz hwu hzu] with x hx hi
  exact three_change ha (ENNReal.toReal_pos hx.ne' (measure_ne_top _ _)) _

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmAnchor -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass
set_option maxHeartbeats 480000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local instance bCountPalmPerimeter : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology


open HarmonicKernel RadialMeasure
/-! The equilateral triple acts on both components of the radial record. -/
variable {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)

def second (hζ : IsPrimitiveRoot ζ 3) : B := ⟨ζ,hζ.norm'_eq_one (by decide)⟩
def third (hζ : IsPrimitiveRoot ζ 3) : B :=
  ⟨ζ^2,by rw [norm_pow,hζ.norm'_eq_one (by decide),one_pow]⟩

include hζ in
theorem log_product {v : ℂ} (h₁ : v ≠ 1) (h₂ : v ≠ ζ) (h₃ : v ≠ ζ^2) :
    Real.log ‖v-1‖ + Real.log ‖v-ζ‖ + Real.log ‖v-ζ^2‖ = Real.log ‖1-v^3‖ := by
  have hg : 1 + ζ + ζ^2 = 0 := by
    simpa [Finset.sum_range_succ] using hζ.geom_sum_eq_zero (by decide)
  have hm : (v-1)*(v-ζ)*(v-ζ^2) = v^3-1 := by
    linear_combination (-v^2+v) * hg + (v-1) * hζ.pow_eq_one
  rw [norm_sub_rev (1 : ℂ),← hm,norm_mul,norm_mul,
    Real.log_mul (mul_ne_zero (norm_sub_pos_iff.mpr h₁).ne' (norm_sub_pos_iff.mpr h₂).ne')
      (norm_sub_pos_iff.mpr h₃).ne',
    Real.log_mul (norm_sub_pos_iff.mpr h₁).ne' (norm_sub_pos_iff.mpr h₂).ne']

theorem anchor_product (a : ℝ) {v : B} (h₁ : v ≠ unitMark)
    (h₂ : v ≠ second hζ) (h₃ : v ≠ third hζ) :
    product a unitMark (second hζ) (third hζ) v = insertion a v := by
  have h := log_product hζ (v := v.val) (mt (Subtype.ext (a2 := unitMark)) h₁)
    (mt (Subtype.ext (a2 := second hζ)) h₂) (mt (Subtype.ext (a2 := third hζ)) h₃)
  simp only [product,pair,kernel,unitMark,second,third,Complex.ofReal_one,one_mul,
    insertion,← Real.exp_add,← h]
  congr 1
  ring

theorem boundary_K (v : ℂ) (w : B) : K v (ray 1 w) = -2 * Real.log ‖v-w.val‖ := by
  have hw : conj w.val * w.val = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,w.property]
    norm_num
  have he : ‖1 - v * conj w.val‖ = ‖v - w.val‖ := by
    have hn : ‖1 - v * conj w.val‖ = ‖(1 - v * conj w.val) * w.val‖ := by rw [norm_mul,w.property,mul_one]
    rw [hn,sub_mul,one_mul,
      mul_assoc,hw,mul_one,norm_sub_rev]
  simp [K,ray,he]

def anchored (a : ℝ) (p : R) := triplePush a unitMark (second hζ) (third hζ) p

def addMarks (a : ℝ) (f : Ω) : Ω := fun i =>
  f i - a * Real.log ‖1 - (allRays.z i unitMark)^3‖

theorem anchor_field (a : ℝ) (p : R) : (anchored hζ a p).1 = addMarks a p.1 := by
  funext i
  let v := allRays.z i unitMark
  have hn (w : B) : v ≠ w.val := fun h =>
    (allRays.inside i unitMark).ne ((congrArg norm h).trans w.property)
  have h := log_product hζ (hn unitMark) (hn (second hζ)) (hn (third hζ))
  change p.1 i + a/2 * K v (ray 1 (third hζ)) + a/2 * K v (ray 1 (second hζ)) +
    a/2 * K v (ray 1 unitMark) = p.1 i - a * Real.log ‖1 - v ^ 3‖
  rw [boundary_K,boundary_K,boundary_K,← h]
  simp only [unitMark,second,third]
  ring

variable {a : ℝ} (ha : 0 < a) (hb : a < 2)
def markedRecord (x : Ω) : R := (addMarks a (record ha hb x).1,sub_inserted ha hb x)

theorem anchor_eq :
    ∀ᵐ x ∂Pstd, anchored hζ a (record ha hb x) = markedRecord ha hb x := by
  filter_upwards [sub_atomless ha hb] with x hx
  refine Prod.ext (anchor_field hζ a _) ?_
  unfold anchored
  rw [product_density]
  let μ := (sub_limit ha hb x : Measure B)
  have hn (w : B) : ∀ᵐ v ∂μ, v ≠ w := by simp [μ,ae_iff]
  apply withDensity_congr_ae
  filter_upwards [hn unitMark,hn (second hζ),hn (third hζ)] with v h₁ h₂ h₃
  exact congrArg ENNReal.ofReal (anchor_product hζ a h₁ h₂ h₃)

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmBiasLaw -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass
set_option maxHeartbeats 480000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local instance bCountPalmAnchor : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology


/-! A fixed-perimeter slice of the equilateral radial insertion.
The change of measure here is on the original Gaussian coordinates. -/
def rebase (a L : ℝ) (p : R) : R :=
  ((fun i => p.1 i + shift a (mass p) L), ENNReal.ofReal L • (unitRecord p).2)

theorem mass_meas : Measurable mass :=
  ((Measure.measurable_coe MeasurableSet.univ).comp measurable_snd).ennreal_toReal

theorem rebase_meas (a L : ℝ) : Measurable (rebase a L) := by
  refine (measurable_pi_lambda _ fun i =>
    ((measurable_pi_apply i).comp measurable_fst).add
      (measurable_const.mul (measurable_const.div mass_meas).log)).prodMk ?_
  apply Measure.measurable_of_measurable_coe
  intro s hs
  exact measurable_const.mul ((Measure.measurable_coe hs).comp (measurable_snd.comp unitRecord_meas))

variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

def moment := ENNReal.ofReal (∫ x, (markedMass ha hb x) ^ (4 / a^2 - 2) ∂Pstd)

theorem moment_positive : 0 < moment ha hb :=
  ENNReal.ofReal_pos.mpr (sub_perimeter_moment ha hb).2

theorem bias_eq (x : Ω) : moment ha hb * sub_bias ha hb x =
    ENNReal.ofReal (markedMass ha hb x ^ (4/a^2 - 2)) := by
  unfold sub_bias DiskDet.Boundary.perimeterBias DiskDet.Boundary.normalize
  rw [sub_normalizer ha hb, moment, ENNReal.mul_div_cancel
    (ENNReal.ofReal_pos.mpr (sub_perimeter_moment ha hb).2).ne' ENNReal.ofReal_ne_top]
  rw [ENNReal.ofReal,Real.toNNReal_rpow_of_nonneg (show 0 ≤ markedMass ha hb x from
    ENNReal.toReal_nonneg)]

def marginal (L : ℝ) := ENNReal.ofReal (2/a) * moment ha hb * ENNReal.ofReal (L ^ (1 - 4/a^2))

theorem scale_factor (x : Ω) (L : ℝ) :
    scaleWeight a (markedMass ha hb x) L = marginal ha hb L * sub_bias ha hb x := by
  have h : 0 ≤ markedMass ha hb x := ENNReal.toReal_nonneg
  rw [scaleWeight, ENNReal.ofReal_mul (mul_nonneg (by positivity) (Real.rpow_nonneg h _)),
    ENNReal.ofReal_mul (by positivity),← bias_eq ha hb,marginal]
  ac_rfl

theorem markedRecord_meas : Measurable (markedRecord ha hb) :=
  (measurable_pi_lambda _ fun i =>
    (((measurable_pi_apply i).comp (measurable_fst.comp (record_meas ha hb))).sub
      measurable_const)).prodMk (sub_inserted_measurable ha hb)

variable {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)

theorem anchor_slice (L : ℝ) {F : R → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, scaleWeight a (mass (anchored hζ a (record ha hb x))) L *
      F (rebase a L (anchored hζ a (record ha hb x))) ∂Pstd) =
    marginal ha hb L * ∫⁻ x, F (rebase a L (markedRecord ha hb x)) ∂sub_tilt ha hb := by
  have hm : Measurable (fun x => F (rebase a L (markedRecord ha hb x))) := hf.comp ((rebase_meas a L).comp (markedRecord_meas ha hb))
  rw [sub_tilt,lintegral_withDensity_eq_lintegral_mul _ (measurable_sub_bias ha hb) hm]
  simp only [Pi.mul_apply]
  rw [← lintegral_const_mul _ ((measurable_sub_bias ha hb).mul hm)]
  apply lintegral_congr_ae
  filter_upwards [anchor_eq hζ ha hb] with x hx
  rw [hx,show mass (markedRecord ha hb x) = markedMass ha hb x from rfl,scale_factor,mul_assoc]

theorem unit_rebase (x : Ω) :
    rebase a 1 (markedRecord ha hb x) =
    ((fun i => (record ha hb x).1 i - a * Real.log ‖1 - (allRays.z i unitMark)^3‖ -
      2/a * Real.log (markedMass ha hb x)), DiskDet.Boundary.unitPerimeter (sub_inserted ha hb x)) := by
  simp only [rebase,unitRecord,markedRecord,addMarks,shift,mass,markedMass,one_div,
    Real.log_inv,mul_neg,sub_eq_add_neg,ENNReal.ofReal_one,one_smul]

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSampling -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass
set_option maxHeartbeats 480000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local instance bCountPalmBiasLaw : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology


open ModeChange
/-! Mark the actual scaled measure three times before changing variables. -/

def stretch (a c : ℝ) := ENNReal.ofReal (Real.exp (a/2*c))
def move (a c : ℝ) (p : R) : R := ((fun i => p.1 i + c), stretch a c • p.2)

theorem move_meas (a : ℝ) : Measurable (fun t : R × ℝ => move a t.2 t.1) := by
  refine (measurable_pi_lambda _ fun i =>
    ((measurable_pi_apply i).comp measurable_fst.fst).add measurable_snd).prodMk ?_
  apply Measure.measurable_of_measurable_coe
  intro s hs
  exact ((measurable_const.mul measurable_snd).exp.ennreal_ofReal).mul
    ((Measure.measurable_coe hs).comp measurable_fst.snd)

theorem three_cost (a c : ℝ) :
    ENNReal.ofReal (Real.exp (-boundaryCharge a * c)) *
      (stretch a c * (stretch a c * stretch a c)) =
    ENNReal.ofReal (Real.exp ((3*a/2-boundaryCharge a)*c)) := by
  unfold stretch
  simp only [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  congr 2
  ring

theorem scaled_marks (a c : ℝ) (μ : Measure B) (F : B → B → B → ℝ≥0∞) :
    ENNReal.ofReal (Real.exp (-boundaryCharge a * c)) *
      (∫⁻ w, ∫⁻ z, ∫⁻ u, F w z u ∂(stretch a c • μ) ∂(stretch a c • μ) ∂(stretch a c • μ)) =
    ∫⁻ w, ∫⁻ z, ∫⁻ u, ENNReal.ofReal (Real.exp ((3*a/2-boundaryCharge a)*c)) * F w z u
      ∂μ ∂μ ∂μ := by
  have hs : stretch a c ≠ ∞ := ENNReal.ofReal_ne_top
  simp_rw [lintegral_smul_measure,smul_eq_mul,lintegral_const_mul' _ _ hs,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← three_cost,mul_assoc]

theorem swap_marks (μ : Measure B) [IsFiniteMeasure μ]
    {F : ℝ × B × B × B → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ c : ℝ, ∫⁻ w, ∫⁻ z, ∫⁻ u, F (c,w,z,u) ∂μ ∂μ ∂μ) =
    ∫⁻ w, ∫⁻ z, ∫⁻ u, ∫⁻ c : ℝ, F (c,w,z,u) ∂volume ∂μ ∂μ ∂μ := by
  have h1 : Measurable (fun p : ℝ × B => ∫⁻ z, ∫⁻ u, F (p.1,p.2,z,u) ∂μ ∂μ) := by
    apply Measurable.lintegral_prod_right
    apply Measurable.lintegral_prod_right
    exact hf.comp (by fun_prop)
  refine (lintegral_lintegral_swap h1.aemeasurable).trans (lintegral_congr fun w => ?_)
  have h2 : Measurable (fun p : ℝ × B => ∫⁻ u, F (p.1,w,p.2,u) ∂μ) := by
    apply Measurable.lintegral_prod_right
    exact hf.comp (by fun_prop)
  refine (lintegral_lintegral_swap h2.aemeasurable).trans (lintegral_congr fun z => ?_)
  have h3 : Measurable (fun p : ℝ × B => F (p.1,w,z,p.2)) := hf.comp (by fun_prop)
  exact lintegral_lintegral_swap h3.aemeasurable

variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

def draw (a : ℝ) (p : R) (F : B × B × B × R → ℝ≥0∞) :=
  ∫⁻ c : ℝ, ENNReal.ofReal (Real.exp (-boundaryCharge a * c)) *
    ∫⁻ w, ∫⁻ z, ∫⁻ u, F (w,z,u,move a c p)
      ∂(move a c p).2 ∂(move a c p).2 ∂(move a c p).2

theorem draw_eq (p : R) [IsFiniteMeasure p.2]
    {F : B × B × B × R → ℝ≥0∞} (hf : Measurable F) :
    draw a p F = ∫⁻ w, ∫⁻ z, ∫⁻ u, ∫⁻ c : ℝ,
      ENNReal.ofReal (Real.exp ((3*a/2-boundaryCharge a)*c)) * F (w,z,u,move a c p)
      ∂volume ∂p.2 ∂p.2 ∂p.2 := by
  have hm : Measurable (fun t : ℝ × B × B × B =>
      ENNReal.ofReal (Real.exp ((3*a/2-boundaryCharge a)*t.1)) *
        F (t.2.1,t.2.2.1,t.2.2.2,move a t.1 p)) :=
    ((measurable_const.mul measurable_fst).exp.ennreal_ofReal).mul
      (hf.comp (measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk
      (measurable_snd.snd.snd.prodMk ((move_meas a).comp (measurable_const.prodMk measurable_fst))))))
  refine Eq.trans ?_ (swap_marks p.2 hm)
  exact lintegral_congr fun c => scaled_marks a c p.2 (fun w z u => F (w,z,u,move a c p))

include ha in
theorem move_eq {p : R} (hp : 0 < p.2 univ) (ht : p.2 univ ≠ ∞)
    {L : ℝ} (hL : 0 < L) :
    move a (shift a (mass p) L) p = rebase a L p := by
  have hn : 0 < mass p := ENNReal.toReal_pos hp.ne' ht
  have he : stretch a (shift a (mass p) L) = ENNReal.ofReal L * (p.2 univ)⁻¹ := by
    rw [stretch,shift,← mul_assoc,show a/2*(2/a) = 1 by field_simp,one_mul,
      Real.exp_log (div_pos hL hn),ENNReal.ofReal_div_of_pos hn,mass,Measure.real,
      ENNReal.ofReal_toReal ht,div_eq_mul_inv]
  unfold move rebase unitRecord DiskDet.Boundary.unitPerimeter
  simp only [he,mul_smul]

def slice (a : ℝ) (p : R) (F : R → ℝ≥0∞) :=
  ∫⁻ L : ℝ in Ioi 0, scaleWeight a (mass p) L * F (rebase a L p)

theorem marked_draw {F : B × B × B × R → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, draw a (record ha hb x) F ∂Pstd) =
    ∫⁻ w, ∫⁻ z, ∫⁻ u, interaction a w z u *
      (∫⁻ x, slice a (triplePush a w z u (record ha hb x))
        (fun p => F (w,z,u,p)) ∂Pstd) ∂mCircle ∂mCircle ∂mCircle := by
  have hm : Measurable (fun p : (B × B × B × R) × ℝ =>
      F (p.1.1,p.1.2.1,p.1.2.2.1,move a p.2 p.1.2.2.2)) :=
    hf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
      (measurable_fst.snd.snd.fst.prodMk ((move_meas a).comp
        (measurable_fst.snd.snd.snd.prodMk measurable_snd)))))
  refine Eq.trans ?_ ((perimeter_three ha hb hm).trans ?_)
  · apply lintegral_congr
    intro x
    haveI : IsFiniteMeasure (record ha hb x).2 :=
      (inferInstance : IsFiniteMeasure (sub_limit ha hb x : Measure B))
    exact draw_eq _ hf
  refine lintegral_congr fun w => lintegral_congr_ae ?_
  have hn (v : B) : ∀ᵐ z ∂mCircle, v ≠ z := by simp [ae_iff]
  filter_upwards [hn w] with z hwz
  apply lintegral_congr_ae
  filter_upwards [hn w, hn z] with u hwu hzu
  refine congrArg (interaction a w z u * ·) (lintegral_congr_ae ?_)
  filter_upwards [triple_positive ha hb w z u,triple_finite ha hb hwz hwu hzu] with x hx hi
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
  rw [move_eq ha hx (measure_ne_top _ _) (mem_Ioi.mp hL)]

end DiskDet.TripleAction.Palm

end
end
