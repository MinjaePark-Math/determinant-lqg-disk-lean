import DiskDet.DiskChartGroup
import DiskDet.CriticalRescaling
import DiskDet.LocalLimit

/-! ## InverseMarkHaar -/
section
/-!
# Inverse marks and the Haar integral for the quantum disk

The group operation in image coordinates is composition. Haar measure
in inverse coordinates is defined by pushforward, so inversion invariance
is never assumed. The fixed target in the paper is TripleAction.target.

* pre_preserving and three_point_integral identify the joint marks and
  automorphism under a random change of representative.
* marked_embedding lifts an unmarked harmonic identity without changing
  the constant. push_cont uses the weak topology on finite lengths.
* pointwise_limit derives convergence of the varying fixed-perimeter
  slices using the actual near-critical chart and rescaling.
* from_unmarked lists the remaining inputs. In particular, the action
  on local distributions, the unmarked insertion formula, the law of
  the selected representative and the two underlying limits are not
  constructed here.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction
open MobiusChart CriticalLocalization PerimeterDraw
set_option maxHeartbeats 800000

theorem weakCompact : WeaklyLocallyCompactSpace Triple := by
  constructor
  intro p
  have hp := (spacing_pos _).mpr (marks_distinct p)
  exact ⟨_,compact_separated p (half_pos hp),
    (spacing_cont.comp marks_cont).continuousAt.eventually
      (le_mem_nhds (half_lt_self hp))⟩

theorem localCompact : LocallyCompactSpace Triple := by
  letI := weakCompact
  infer_instance

/-- The preimages of r, in coordinates where g sends t to g. -/
def pre (t r : Triple) (g : Triple) : Triple := act g t r

theorem pre_cont (t r : Triple) : Continuous (pre t r) :=
  continuous_act continuous_id continuous_const continuous_const

theorem pre_swap (t r g : Triple) : pre r t (pre t r g) = g := by
  change act (act g t r) r t = g
  have h := act_rebase t g (act g t r) t
  rwa [act_inv,act_source,eq_comm] at h

def preHomeo (t r : Triple) : Triple ≃ₜ Triple where
  toFun := pre t r
  invFun := pre r t
  left_inv := pre_swap t r
  right_inv := pre_swap r t
  continuous_toFun := pre_cont t r
  continuous_invFun := pre_cont r t

theorem pre_normalize (t r g : Triple) {z : ℂ} (hz : Inside z) :
    normalize (pre t r g) r z = normalize t g z := by
  have h := move_chart t g (act g t r) hz
  rw [act_inv] at h
  exact h.symm

theorem pre_change (t r g : Triple) : pre t t (act r t g) = pre t r g := by
  have h' : act (act r t g) t t = act g t r := by
    apply (preHomeo t t).injective
    change pre t t (pre t t (act r t g)) = act (act g t r) t t
    rw [pre_swap]
    have he := act_comp r t (act g t r) r t
    rw [act_source,show act (act g t r) r t = g from pre_swap t r g] at he
    exact he
  exact h'

/-- Left Haar in the image chart. The reference t fixes the identity. -/
noncomputable def imageHaar (t : Triple) : Measure Triple :=
  letI := groupAt t
  letI := topological t
  letI := localCompact
  Measure.haar

instance image_local (t : Triple) : IsLocallyFiniteMeasure (imageHaar t) := by
  letI := groupAt t
  letI := topological t
  letI := localCompact
  unfold imageHaar
  infer_instance

instance image_sigma (t : Triple) : SigmaFinite (imageHaar t) := by
  letI := groupAt t
  letI := topological t
  letI := localCompact
  unfold imageHaar
  infer_instance

instance image_ne (t : Triple) : NeZero (imageHaar t) := by
  letI := groupAt t
  letI := topological t
  letI := localCompact
  unfold imageHaar
  infer_instance

theorem left_preserving (t p q : Triple) :
    MeasurePreserving (act p q) (imageHaar t) (imageHaar t) := by
  letI := groupAt t
  letI := topological t
  letI := localCompact
  have he : act p q = fun g => act p q t * g := funext (act_rebase p q t)
  rw [he]
  exact measurePreserving_mul_left Measure.haar _

def inverseHaar (t : Triple) := (imageHaar t).map (pre t t)

instance inverse_sigma (t : Triple) : SigmaFinite (inverseHaar t) :=
  (preHomeo t t).toMeasurableEquiv.sigmaFinite_map

instance inverse_ne (t : Triple) : NeZero (inverseHaar t) := by
  constructor
  intro h
  have he : inverseHaar t univ = 0 := by rw [h]; rfl
  rw [inverseHaar,Measure.map_apply (pre_cont t t).measurable MeasurableSet.univ,
    preimage_univ] at he
  exact NeZero.ne (imageHaar t univ) he

instance inverse_local (t : Triple) : IsLocallyFiniteMeasure (inverseHaar t) := by
  constructor
  intro x
  obtain ⟨s,hs,ho,hf⟩ := (imageHaar t).exists_isOpen_measure_lt_top (pre t t x)
  have hv := ho.preimage (pre_cont t t)
  refine ⟨_,hv.mem_nhds (show x ∈ pre t t ⁻¹' s from hs),?_⟩
  rw [inverseHaar,Measure.map_apply (pre_cont t t).measurable hv.measurableSet]
  exact lt_of_le_of_lt (measure_mono (fun y hy => by
    change pre t t (pre t t y) ∈ s at hy; rwa [pre_swap] at hy)) hf

theorem pre_preserving (t r : Triple) :
    MeasurePreserving (pre t r) (imageHaar t) (inverseHaar t) := by
  have he : pre t r = pre t t ∘ act r t := funext fun g => (pre_change t r g).symm
  refine ⟨(pre_cont t r).measurable,?_⟩
  rw [he,← Measure.map_map (pre_cont t t).measurable (left_preserving t r t).measurable,
    (left_preserving t r t).map_eq]
  rfl

end DiskDet.TripleAction

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction
open MobiusChart CriticalLocalization PerimeterDraw Sobolev UniformEmbedding
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
attribute [local instance] perimeter_countable perimeter_pseudo

def edge (p q : Triple) (x : Boundary) : Boundary :=
  ⟨normalize p q x,normalize_boundary p q x.property⟩

theorem edge_cont {X : Type*} [TopologicalSpace X] {p q : X → Triple} {z : X → Boundary}
    (hp : Continuous p) (hq : Continuous q) (hz : Continuous z) :
    Continuous (fun x => edge (p x) (q x) (z x)) :=
  (continuous_eval hp hq (continuous_subtype_val.comp hz)
    (fun x => (z x).property.le)).subtype_mk _

theorem edge_meas (p q : Triple) : Measurable (edge p q) :=
  (show Continuous (edge p q) from edge_cont continuous_const continuous_const continuous_id).measurable

def move (p q : Triple) : Points → Points :=
  Prod.map (edge p q) (Prod.map (edge p q) (edge p q))

theorem move_meas (p q : Triple) : Measurable (move p q) :=
  (edge_meas p q).prodMap ((edge_meas p q).prodMap (edge_meas p q))

def swap (w : Points) : Points := (w.1,w.2.2,w.2.1)

theorem swap_marks (t r : Triple) : cyclic t (swap (marks r)) = r := by
  obtain ⟨ha,hb,hc⟩ := marks_distinct r
  rw [cyclic_eq t (show distinct (swap (marks r)) from ⟨hb,ha,hc.symm⟩)]
  apply Subtype.ext
  rw [sortMarks_val]
  split
  · rename_i h
    exact False.elim ((not_lt.mpr r.property.2.2.2.2.2.le) h)
  · rfl

theorem cyclic_cases (t : Triple) {w : Points} (hw : distinct w) :
    w = marks (cyclic t w) ∨ w = swap (marks (cyclic t w)) := by
  rw [cyclic_eq t hw]
  have he := sortMarks_val (labelled ⟨w,hw⟩)
  split at he
  · exact Or.inl (Prod.ext (Subtype.ext (congrArg Prod.fst he.symm))
      (Prod.ext (Subtype.ext (congrArg (fun x => x.2.1) he.symm))
        (Subtype.ext (congrArg (fun x => x.2.2) he.symm))))
  · exact Or.inr (Prod.ext (Subtype.ext (congrArg Prod.fst he.symm))
      (Prod.ext (Subtype.ext (congrArg (fun x => x.2.2) he.symm))
        (Subtype.ext (congrArg (fun x => x.2.1) he.symm))))

theorem move_cyclic (t p q : Triple) {w : Points} (hw : distinct w) :
    cyclic t (move p q w) = act p q (cyclic t w) := by
  rcases cyclic_cases t hw with h|h
  · conv_lhs => rw [h]
    exact marks_cyclic t (act p q (cyclic t w))
  · conv_lhs => rw [h]
    exact swap_marks t (act p q (cyclic t w))

def circle (p q : Triple) (x : BoundaryPoint) := rim.symm (edge p q (rim x))

theorem circle_cont {X : Type*} [TopologicalSpace X] {p q : X → Triple} {x : X → BoundaryPoint}
    (hp : Continuous p) (hq : Continuous q) (hx : Continuous x) :
    Continuous (fun u => circle (p u) (q u) (x u)) :=
  rim.symm.continuous.comp (edge_cont hp hq (rim.continuous.comp hx))

theorem continuous_circle (p q : Triple) : Continuous (circle p q) :=
  circle_cont continuous_const continuous_const continuous_id

def push (p q : Triple) (ν : Perimeter) : Perimeter :=
  (finite ν).map (circle p q)

theorem push_mass (p q : Triple) (ν : Perimeter) :
    (finite (push p q ν)).mass = (finite ν).mass :=
  (FiniteMeasure.map_apply _ (continuous_circle p q).measurable MeasurableSet.univ).trans
    (by rw [preimage_univ]; rfl)

theorem push_dilate (p q : Triple) (k : ℝ≥0) (ν : Perimeter) :
    push p q (dilate k ν) = dilate k (push p q ν) :=
  FiniteMeasure.map_smul k (finite ν)

theorem push_length (p q : Triple) (ν : Perimeter) :
    length (push p q ν) = (length ν).map (edge p q) := by
  change ((finite ν).toMeasure.map (circle p q)).map rim =
    ((finite ν).toMeasure.map rim).map (edge p q)
  rw [Measure.map_map rim.continuous.measurable (continuous_circle p q).measurable,
    Measure.map_map (edge_meas p q) rim.continuous.measurable]
  congr 1

theorem push_nonzero (p q : Triple) {ν : Perimeter} (hν : finite ν ≠ 0) :
    finite (push p q ν) ≠ 0 :=
  (finite _).mass_nonzero_iff.mp ((push_mass p q ν).symm ▸ (finite ν).mass_nonzero_iff.mpr hν)

theorem push_draw (p q : Triple) {ν : Perimeter} (hν : finite ν ≠ 0) :
    draw (push p q ν) = (draw ν).map (edge p q) := by
  rw [draw_positive (push_nonzero p q hν),draw_positive hν,push_length,
    Measure.map_apply (edge_meas p q) MeasurableSet.univ,preimage_univ,Measure.map_smul]

theorem push_iid (p q : Triple) {ν : Perimeter} (hν : finite ν ≠ 0) :
    iid (push p q ν) = (iid ν).map (move p q) := by
  rw [iid_eval,iid_eval,push_draw p q hν,Measure.map_prod_map _ _ (edge_meas p q) (edge_meas p q),
    Measure.map_prod_map _ _ (edge_meas p q) ((edge_meas p q).prodMap (edge_meas p q))]
  rfl

theorem circle_joint : Continuous (fun u : (Triple × Triple) × BoundaryPoint =>
    circle u.1.1 u.1.2 u.2) :=
  circle_cont (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst)
    continuous_snd

theorem prob_push_eq (r : Triple × Triple) (μ : ProbabilityMeasure BoundaryPoint) :
    μ.map (continuous_circle r.1 r.2).measurable.aemeasurable =
      ((diracProba r).prod μ).map circle_joint.measurable.aemeasurable := by
  apply Subtype.ext
  simp only [ProbabilityMeasure.val_eq_to_measure,ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_prod,diracProba,ProbabilityMeasure.coe_mk,Measure.dirac_prod]
  rw [Measure.map_map circle_joint.measurable measurable_prodMk_left]
  rfl

theorem prob_push_cont {X : Type*} [TopologicalSpace X] {p q : X → Triple}
    {μ : X → ProbabilityMeasure BoundaryPoint} (hp : Continuous p) (hq : Continuous q)
    (hm : Continuous μ) : Continuous (fun x =>
      (μ x).map (continuous_circle (p x) (q x)).measurable.aemeasurable) := by
  simp_rw [fun x => prob_push_eq (p x,q x) (μ x)]
  exact (ProbabilityMeasure.continuous_map circle_joint).comp
    (ProbabilityMeasure.continuous_prod.comp
      ((continuous_diracProba.comp (hp.prodMk hq)).prodMk hm))

theorem padded_push (p q : Triple) (ν : Perimeter) (f : BoundaryPoint →ᵇ ℝ≥0) :
    (finite (push p q ν)).testAgainstNN f +
      (anchor.map (continuous_circle p q).measurable.aemeasurable).toFiniteMeasure.testAgainstNN f =
      (massChart ν).1 * ((massChart ν).2.map
        (continuous_circle p q).measurable.aemeasurable).toFiniteMeasure.testAgainstNN f := by
  have he : (padded ν).map (circle p q) =
      (massChart ν).1 • ((massChart ν).2.map
        (continuous_circle p q).measurable.aemeasurable).toFiniteMeasure := by
    conv_lhs => rw [(padded ν).self_eq_mass_smul_normalize,FiniteMeasure.map_smul]
    rfl
  rw [← smul_eq_mul,← FiniteMeasure.smul_testAgainstNN_apply,← he,
    padded,FiniteMeasure.map_add (continuous_circle p q).measurable]
  rw [← ENNReal.coe_inj,ENNReal.coe_add]
  simp only [FiniteMeasure.testAgainstNN_coe_eq,FiniteMeasure.toMeasure_add,lintegral_add_measure]
  rfl

theorem push_cont {X : Type*} [TopologicalSpace X] {p q : X → Triple} {ν : X → Perimeter}
    (hp : Continuous p) (hq : Continuous q) (hv : Continuous ν) :
    Continuous (fun x => push (p x) (q x) (ν x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  change Tendsto (fun y => finite (push (p y) (q y) (ν y))) (𝓝 x)
    (𝓝 (finite (push (p x) (q x) (ν x))))
  apply FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mpr
  intro f
  have ht := massChart_cont.comp hv
  have hm := ht.fst.mul ((ProbabilityMeasure.continuous_testAgainstNN_eval f).comp
    (prob_push_cont hp hq ht.snd))
  have ha := (ProbabilityMeasure.continuous_testAgainstNN_eval f).comp
    (prob_push_cont hp hq (continuous_const (y := anchor)))
  have h := (hm.tendsto x).sub (ha.tendsto x)
  simp only [Function.comp_def,← padded_push,add_tsub_cancel_right] at h
  exact h

end DiskDet.TripleAction

open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction
open MobiusChart CriticalLocalization PerimeterDraw Sobolev UniformEmbedding
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
attribute [local instance] perimeter_countable perimeter_pseudo

/-- For a fixed representative, applying the inverse map to the boundary
measure then sampling gives exactly the moved sorted samples. -/
theorem sampling (t g : Triple) {ν : Perimeter} (hn : finite ν ≠ 0)
    [NoAtoms (finite ν).toMeasure] {F : Triple → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ w, F (cyclic t w) ∂iid (push g t ν)) =
      ∫⁻ w, F (pre t (cyclic t w) g) ∂iid ν := by
  rw [push_iid g t hn,lintegral_map (show Measurable (fun w => F (cyclic t w)) from hF.comp (cyclic_meas t)) (move_meas g t)]
  apply lintegral_congr_ae
  filter_upwards [distinct_ae hn] with w hw
  exact congrArg F (move_cyclic t g t hw)

theorem pre_integral (t r : Triple) {F : Triple × Triple → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ g, F (g,pre t r g) ∂imageHaar t) =
      ∫⁻ u, F (pre r t u,u) ∂inverseHaar t := by
  have hm : Measurable (fun u => F (pre r t u,u)) :=
    hF.comp ((pre_cont r t).measurable.prodMk measurable_id')
  rw [← (pre_preserving t r).map_eq,lintegral_map hm (pre_cont t r).measurable]
  simp only [pre_swap]

theorem pre_meas {X : Type*} [MeasurableSpace X] {t r g : X → Triple}
    (ht : Measurable t) (hr : Measurable r) (hg : Measurable g) :
    Measurable (fun x => pre (t x) (r x) (g x)) := by
  have hc : Continuous (fun z : Triple × Triple × Triple => act z.1 z.2.1 z.2.2) :=
    continuous_act continuous_fst continuous_snd.fst continuous_snd.snd
  exact hc.measurable.comp (hg.prodMk (ht.prodMk hr))

/-- Haar change of representative with three samples, testing the *joint*
law of the chart and the marks. On the right u denotes the three inverse
images of t. The original automorphism is normalize u (cyclic t w). -/
theorem three_point_integral (t : Triple) {ν : Perimeter} (hn : finite ν ≠ 0)
    [NoAtoms (finite ν).toMeasure] {F : Triple × Triple → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ g, ∫⁻ w, F (g,cyclic t w) ∂iid (push g t ν) ∂imageHaar t) =
      ∫⁻ u, ∫⁻ w, F (pre (cyclic t w) t u,u) ∂iid ν ∂inverseHaar t := by
  have h1 : Measurable (fun z : Triple × Points =>
      F (z.1,pre t (cyclic t z.2) z.1)) :=
    hF.comp (measurable_fst.prodMk
      (pre_meas measurable_const ((cyclic_meas t).comp measurable_snd) measurable_fst))
  have h2 : Measurable (fun z : Points × Triple =>
      F (pre (cyclic t z.1) t z.2,z.2)) :=
    hF.comp ((pre_meas ((cyclic_meas t).comp measurable_fst)
      measurable_const measurable_snd).prodMk measurable_snd)
  calc
    _ = ∫⁻ g, ∫⁻ w, F (g,pre t (cyclic t w) g) ∂iid ν ∂imageHaar t :=
      lintegral_congr fun g => sampling t g hn
        (F := fun r => F (g,r)) (hF.comp measurable_prodMk_left)
    _ = ∫⁻ w, ∫⁻ g, F (g,pre t (cyclic t w) g) ∂imageHaar t ∂iid ν :=
      lintegral_lintegral_swap h1.aemeasurable
    _ = ∫⁻ w, ∫⁻ u, F (pre (cyclic t w) t u,u) ∂inverseHaar t ∂iid ν :=
      lintegral_congr fun w => pre_integral t (cyclic t w) hF
    _ = _ := lintegral_lintegral_swap h2.aemeasurable

theorem chart_factor (t r u : Triple) {z : ℂ} (hz : Inside z) :
    normalize t (pre r t u) z = normalize t r (normalize u t z) := by
  rw [chain u t r hz]
  exact (pre_normalize t r (pre r t u) hz).symm.trans (by rw [pre_swap])

theorem push_chain (p q r : Triple) (ν : Perimeter) :
    push q r (push p q ν) = push p r ν := by
  change FiniteMeasure.map ((finite ν).map (circle p q)) (circle q r) =
    (finite ν).map (circle p r)
  apply Subtype.ext
  change ((finite ν).toMeasure.map (circle p q)).map (circle q r) = (finite ν).toMeasure.map (circle p r)
  rw [Measure.map_map (continuous_circle q r).measurable (continuous_circle p q).measurable]
  congr 1
  funext x
  exact Subtype.ext (chain p q r (rim x).property.le)

theorem push_factor (t r u : Triple) (ν : Perimeter) :
    push (pre r t u) t ν = push t u (push r t ν) := by
  rw [push_chain]
  change FiniteMeasure.map (finite ν) (circle (pre r t u) t) =
    (finite ν).map (circle r u)
  congr 1
  funext x
  exact Subtype.ext (pre_normalize r t u (rim x).property.le)

end DiskDet.TripleAction

open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction
open MobiusChart CriticalLocalization PerimeterDraw Sobolev UniformEmbedding
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
attribute [local instance] perimeter_countable perimeter_pseudo

abbrev Observation := Pair × Triple → LocalDual
abbrev Disks := ℝ → ProbabilityMeasure Pair

/-- The field observation A is kept explicit. The boundary action and
all three sampling coordinates are the actual ones. -/
def viewPair (t : Triple) (A : Observation) (x : Pair) (g : Triple) : Pair :=
  (A (x,g),push g t x.2)

theorem view_meas (t : Triple) {A : Observation} (hA : Measurable A) :
    Measurable (Function.uncurry (viewPair t A)) :=
  hA.prodMk (push_cont continuous_snd continuous_const continuous_fst.snd).measurable

def observed (t : Triple) (A : Observation) (u : Triple) (x : Pair) (w : Points) : State :=
  (viewPair t A x (pre (cyclic t w) t u),u)

theorem observed_meas (t : Triple) {A : Observation} (hA : Measurable A)
    {X : Type*} [MeasurableSpace X] {u : X → Triple} {x : X → Pair} {w : X → Points}
    (hu : Measurable u) (hx : Measurable x) (hw : Measurable w) :
    Measurable (fun y => observed t A (u y) (x y) (w y)) :=
  ((view_meas t hA).comp (hx.prodMk
    (pre_meas ((cyclic_meas t).comp hw) measurable_const hu))).prodMk hu

def samples (ρ : ProbabilityMeasure Pair) : ProbabilityMeasure (Pair × Points) :=
  ⟨ρ.toMeasure ⊗ₘ (iid.comap Prod.snd measurable_snd),
    ⟨by rw [Measure.compProd_apply_univ,measure_univ]⟩⟩

theorem sample_integral (ρ : ProbabilityMeasure Pair) {F : Pair × Points → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ z, F z ∂(samples ρ).toMeasure) =
      ∫⁻ x, ∫⁻ w, F (x,w) ∂iid x.2 ∂ρ.toMeasure :=
  Measure.lintegral_compProd hF

def slice (t : Triple) {A : Observation} (hA : Measurable A) (ρ : Disks)
    (u : Parameters) : ProbabilityMeasure State :=
  (samples (ρ u.1)).map
    (observed_meas t hA (measurable_const (a := u.2)) measurable_fst measurable_snd).aemeasurable

theorem slice_integral (t : Triple) {A : Observation} (hA : Measurable A) (ρ : Disks)
    (u : Parameters) {F : State → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂(slice t hA ρ u).toMeasure) =
      ∫⁻ x, ∫⁻ w, F (observed t A u.2 x w) ∂iid x.2 ∂(ρ u.1).toMeasure := by
  have hm : Measurable (fun z : Pair × Points => observed t A u.2 z.1 z.2) :=
    observed_meas t hA measurable_const measurable_fst measurable_snd
  rw [slice,ProbabilityMeasure.toMeasure_map,lintegral_map hF hm]
  exact sample_integral _ (hF.comp hm)

theorem measurable_slice (t : Triple) {A : Observation} (hA : Measurable A)
    {ρ : Disks} (hr : Measurable ρ) : Measurable (slice t hA ρ) := by
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro s hs
  let F := s.indicator (fun _ => (1 : ℝ≥0∞))
  have hF : Measurable F := measurable_const.indicator hs
  have he (u : Parameters) : (slice t hA ρ u).toMeasure s =
      ∫⁻ x, ∫⁻ w, F (observed t A u.2 x w) ∂iid x.2 ∂(ρ u.1).toMeasure := by
    rw [← lintegral_indicator_one hs]
    exact slice_integral t hA ρ u hF
  change Measurable (fun u => (slice t hA ρ u).toMeasure s)
  simp_rw [he]
  let K : Kernel Parameters Pair :=
    ⟨fun u => (ρ u.1).toMeasure,measurable_subtype_coe.comp (hr.comp measurable_fst)⟩
  letI : IsMarkovKernel K := ⟨fun u => (ρ u.1).property⟩
  let G := fun z : (Parameters × Pair) × Points =>
    F (observed t A z.1.1.2 z.1.2 z.2)
  have hG : Measurable G := hF.comp (observed_meas t hA measurable_fst.fst.snd
    measurable_fst.snd measurable_snd)
  exact (joint_test (v := fun z : Parameters × Pair => z.2.2)
    measurable_snd.snd hG).lintegral_kernel_prod_right' (κ := K)

def fixedMass (ρ : Disks) : Prop :=
  ∀ L, 0 < L → ∀ᵐ x ∂(ρ L).toMeasure, ((finite x.2).mass : ℝ) = L

def diffuse (ρ : Disks) : Prop :=
  ∀ L, 0 < L → ∀ᵐ x ∂(ρ L).toMeasure, NoAtoms (finite x.2).toMeasure

theorem slice_parameters (t : Triple) {A : Observation} (hA : Measurable A)
    {ρ : Disks} (hm : fixedMass ρ) (u : Parameters) (hu : 0 < u.1) :
    atParameters u (slice t hA ρ u) := by
  rw [atParameters,slice,ProbabilityMeasure.toMeasure_map]
  have hh : Measurable (fun z : Pair × Points => observed t A u.2 z.1 z.2) :=
    observed_meas t hA measurable_const measurable_fst measurable_snd
  apply (ae_map_iff hh.aemeasurable ((isClosed_eq mass_cont (continuous_const (y := u.1))).inter
    (isClosed_eq continuous_snd (continuous_const (y := u.2)))).measurableSet).mpr
  have he : (samples (ρ u.1)).toMeasure.map Prod.fst = (ρ u.1).toMeasure :=
    Measure.fst_compProd _ (iid.comap Prod.snd measurable_snd)
  have hx := hm u.1 hu
  rw [← he] at hx
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hx] with z hz
  refine ⟨?_,rfl⟩
  change ((finite (push (pre (cyclic t z.2) t u.2) t z.1.2)).mass : ℝ) = u.1
  rw [push_mass]
  exact hz

end DiskDet.TripleAction

open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction
open MobiusChart CriticalLocalization PerimeterDraw Sobolev UniformEmbedding
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
attribute [local instance] perimeter_countable perimeter_pseudo

open SequenceLaw TwoCharge

def markTest (t : Triple) (F : State → ℝ≥0∞) (x : Pair) :=
  ∫⁻ w, F (x,cyclic t w) ∂iid x.2

theorem markTest_meas (t : Triple) {F : State → ℝ≥0∞} (hF : Measurable F) :
    Measurable (markTest t F) :=
  joint_test (v := fun x : Pair => x.2) measurable_snd
    (F := fun z : Pair × Points => F (z.1,cyclic t z.2))
    (hF.comp (measurable_fst.prodMk ((cyclic_meas t).comp measurable_snd)))

theorem left_marked (t : Triple) (b : ℝ) {J : H0 → Perimeter} (hJ : Measurable J)
    {F : State → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂leftLaw t b hJ) =
      ∫⁻ x, markTest t F x ∂(leftLaw t b hJ).map Prod.fst := by
  have hm := markTest_meas t hF
  rw [left_marginal,lintegral_map hm (readPair_meas hJ),
    lintegral_prod _ (show Measurable (fun z => markTest t F (readPair J z)) from hm.comp (readPair_meas hJ)).aemeasurable,left_integral t b hJ hF]
  apply lintegral_congr
  intro c
  rw [orderedLocal_test t _ hF]
  let H := fun x : DiskPair => markTest t F (localCode x.1,x.2)
  have hh : Measurable H := hm.comp
    ((measurable_localCode.comp measurable_fst).prodMk measurable_snd)
  change (∫⁻ x, H x ∂(sliceLaw b c hJ).toMeasure) = _
  rw [sliceLaw,ProbabilityMeasure.toMeasure_map,lintegral_map hh
    ((record_measurable hJ).comp (shifted_meas.comp
      ((measurable_const (a := c)).prodMk measurable_id')))]
  rfl

theorem fixed_integral (t : Triple) {A : Observation} (hA : Measurable A)
    {ρ : Disks} (hm : fixedMass ρ) (hd : diffuse ρ) {L : ℝ} (hL : 0 < L)
    {F : State → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, ∫⁻ g, markTest t F (viewPair t A x g) ∂imageHaar t ∂(ρ L).toMeasure) =
      ∫⁻ u, ∫⁻ z, F z ∂(slice t hA ρ (L,u)).toMeasure ∂inverseHaar t := by
  let G := fun z : (Pair × Triple) × Points => F (observed t A z.1.2 z.1.1 z.2)
  have hg : Measurable G :=
    hF.comp (observed_meas t hA measurable_fst.snd measurable_fst.fst measurable_snd)
  let H := fun z : Pair × Triple => ∫⁻ w, G (z,w) ∂iid z.1.2
  have hh : Measurable H := joint_test measurable_fst.snd hg
  calc
    _ = ∫⁻ x, ∫⁻ u, H (x,u) ∂inverseHaar t ∂(ρ L).toMeasure := by
      apply lintegral_congr_ae
      filter_upwards [hm L hL,hd L hL] with x hx hdx
      letI := hdx
      have hn : finite x.2 ≠ 0 := by
        intro he
        rw [he] at hx
        exact hL.ne hx
      have hv : Measurable (fun g => viewPair t A x g) :=
        (view_meas t hA).comp measurable_prodMk_left
      exact three_point_integral t hn
        (F := fun z => F (viewPair t A x z.1,z.2))
        (hF.comp ((hv.comp measurable_fst).prodMk measurable_snd))
    _ = ∫⁻ u, ∫⁻ x, H (x,u) ∂(ρ L).toMeasure ∂inverseHaar t :=
      lintegral_lintegral_swap hh.aemeasurable
    _ = _ := lintegral_congr fun u => (slice_integral t hA ρ (L,u) hF).symm

/-- This is the unmarked harmonic input, with no mark or chart law assumed. -/
def Unmarked (t : Triple) (A : Observation) (ρ : Disks) (μ : Measure Pair)
    (C p : ℝ) : Prop :=
  ∀ F : Pair → ℝ≥0∞, Measurable F →
    (∫⁻ x, F x ∂μ) =
      ∫⁻ L, ∫⁻ x, ∫⁻ g, F (viewPair t A x g) ∂imageHaar t ∂(ρ L).toMeasure
        ∂perimeterLaw C p

/-- Disintegrate the joint marked law using inverse evaluation, with the
same constant as the unmarked formula for the infinite law. -/
theorem marked_embedding (t : Triple) {A : Observation} (hA : Measurable A)
    {ρ : Disks} (hr : Measurable ρ) (hm : fixedMass ρ) (hd : diffuse ρ)
    (b : ℝ) {J : H0 → Perimeter} (hJ : Measurable J) {C p : ℝ}
    (he : Unmarked t A ρ ((leftLaw t b hJ).map Prod.fst) C p) :
    leftLaw t b hJ = family (measurable_slice t hA hr) ∘ₘ
      ((perimeterLaw C p).prod (inverseHaar t)) := by
  apply Measure.ext_of_lintegral
  intro F hF
  let K := family (measurable_slice t hA hr)
  have hk : Measurable (fun u => ∫⁻ z, F z ∂K u) := hF.lintegral_kernel
  rw [left_marked t b hJ hF,he _ (markTest_meas t hF),
    Measure.lintegral_bind K.aemeasurable hF.aemeasurable,lintegral_prod _ hk.aemeasurable]
  apply lintegral_congr_ae
  have hp : ∀ᵐ L ∂perimeterLaw C p, 0 < L :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hp] with L hL
  exact fixed_integral t hA hm hd hL hF

end DiskDet.TripleAction

open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction
open MobiusChart CriticalLocalization PerimeterDraw Sobolev UniformEmbedding
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
attribute [local instance] perimeter_countable perimeter_pseudo

/-- The field part of a re-embedding is written independently of the
boundary measure. The action law and regularity are explicit premises. -/
abbrev FieldView := LocalDual × Triple → LocalDual

def fieldView (T : FieldView) : Observation := fun z => T (z.1.1,z.2)

theorem fieldView_meas {T : FieldView} (ht : Measurable T) : Measurable (fieldView T) :=
  ht.comp (measurable_fst.fst.prodMk measurable_snd)

def ActionLaw (t : Triple) (T : FieldView) : Prop :=
  ∀ (h : LocalDual) (g k : Triple), T (T (h,g),k) = T (h,act t g k)

def selectChart (t : Triple) (T : FieldView) (z : Pair × Points) : Pair :=
  viewPair t (fieldView T) z.1 (cyclic t z.2)

theorem select_meas (t : Triple) {T : FieldView} (ht : Measurable T) :
    Measurable (selectChart t T) :=
  (view_meas t (fieldView_meas ht)).comp
    (measurable_fst.prodMk ((cyclic_meas t).comp measurable_snd))

def selected (t : Triple) {T : FieldView} (ht : Measurable T)
    (ρ : Disks) (L : ℝ) : ProbabilityMeasure Pair :=
  (samples (ρ L)).map (select_meas t ht).aemeasurable

def embed (t : Triple) (T : FieldView) (u : Triple) (x : Pair) : State :=
  ((T (x.1,pre t t u),push t u x.2),u)

theorem embed_meas (t : Triple) {T : FieldView} (ht : Measurable T) (u : Triple) :
    Measurable (embed t T u) :=
  ((ht.comp (measurable_fst.prodMk measurable_const)).prodMk
    (push_cont continuous_const continuous_const continuous_snd).measurable).prodMk measurable_const

theorem embed_cont (t : Triple) {T : FieldView}
    (hc : ∀ g, Continuous (fun h => T (h,g))) (u : Triple) : Continuous (embed t T u) :=
  (((hc _).comp continuous_fst).prodMk
    (push_cont continuous_const continuous_const continuous_snd)).prodMk continuous_const

theorem observed_factor (t : Triple) {T : FieldView} (ha : ActionLaw t T)
    (u : Triple) (x : Pair) (w : Points) :
    observed t (fieldView T) u x w = embed t T u (selectChart t T (x,w)) := by
  let r := cyclic t w
  have he : act t r (pre t t u) = pre r t u := by
    change act t r (act u t t) = act u r t
    rw [act_comp,act_source]
  refine Prod.ext ?_ rfl
  apply Prod.ext
  · change T (x.1,pre r t u) = T (T (x.1,r),pre t t u)
    rw [ha,he]
  · exact push_factor t r u x.2

theorem slice_factor (t : Triple) {T : FieldView} (ht : Measurable T)
    (ha : ActionLaw t T) (ρ : Disks) (u : Parameters) :
    (slice t (fieldView_meas ht) ρ u).toMeasure =
      (selected t ht ρ u.1).toMeasure.map (embed t T u.2) := by
  rw [slice,ProbabilityMeasure.toMeasure_map,selected,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (embed_meas t ht _) (select_meas t ht)]
  apply congrArg (fun f => (samples (ρ u.1)).toMeasure.map f)
  exact funext fun z => observed_factor t ha u.2 z.1 z.2

def increase (k : ℝ≥0) (x : Pair) : Pair := (x.1,dilate k x.2)

theorem increase_cont (k : ℝ≥0) : Continuous (increase k) :=
  continuous_fst.prodMk ((continuous_dilate k).comp continuous_snd)

def adjusted (t : Triple) {T : FieldView} (ht : Measurable T)
    (ρ : Disks) (k : ℝ≥0) (L : ℝ) : ProbabilityMeasure Pair :=
  (selected t ht ρ (L / k)).map (increase_cont k).measurable.aemeasurable

theorem transported_slice (t : Triple) {T : FieldView} (ht : Measurable T)
    (ha : ActionLaw t T) (ρ : Disks) (k : ℝ≥0) (u : Parameters) :
    (transport k (slice t (fieldView_meas ht) ρ) u).toMeasure =
      (adjusted t ht ρ k u.1).toMeasure.map (embed t T u.2) := by
  rw [transport,ProbabilityMeasure.toMeasure_map,slice_factor t ht ha,adjusted,
    ProbabilityMeasure.toMeasure_map,Measure.map_map (continuous_stretch k).measurable
      (embed_meas t ht _),Measure.map_map (embed_meas t ht _) (increase_cont k).measurable]
  change (selected t ht ρ (u.1 / k)).toMeasure.map (stretch k ∘ embed t T u.2) = _
  congr 1
  funext x
  exact Prod.ext (Prod.ext rfl (push_dilate t u.2 k x.2).symm) rfl

end DiskDet.TripleAction

open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction
open MobiusChart CriticalLocalization PerimeterDraw Sobolev UniformEmbedding
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
attribute [local instance] perimeter_countable perimeter_pseudo

open ModeChange NearCritical SequenceLaw
attribute [local instance] ModeChange.TranslationTail.boundarySecondCountable
  ModeChange.TranslationTail.boundaryBorel

/-- Parameters for the local harmonic field in Definition 3.3. -/
def coefficients (β L : ℝ) := (1 / boundaryCharge β, 2 / β * Real.log L)

def putLength (L : ℝ) (z : (ℝ × ℝ) × Chart) : Pair :=
  (z.1.1 • (z.2.1 + z.1.2 • localCode oneImage),dilate L.toNNReal z.2.2.toFiniteMeasure)

theorem put_cont (L : ℝ) : Continuous (putLength L) := by
  exact (continuous_fst.fst.smul (continuous_snd.fst.add
    (continuous_fst.snd.smul continuous_const))).prodMk
    ((continuous_dilate _).comp
      (ProbabilityMeasure.toFiniteMeasure_continuous.comp continuous_snd.snd))

def atLength (β L : ℝ) (ν : ProbabilityMeasure Chart) : ProbabilityMeasure Pair :=
  ((diracProba (coefficients β L)).prod ν).map (put_cont L).measurable.aemeasurable

theorem atLength_eval (β L : ℝ) (ν : ProbabilityMeasure Chart) :
    (atLength β L ν).toMeasure =
      ν.toMeasure.map (fun x => putLength L (coefficients β L,x)) := by
  simp only [atLength,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,
    diracProba,ProbabilityMeasure.coe_mk,Measure.dirac_prod]
  rw [Measure.map_map (put_cont L).measurable measurable_prodMk_left]
  rfl

theorem atLength_limit {β : ℕ → ℝ} {ρ : ℕ → ProbabilityMeasure Chart}
    {ν : ProbabilityMeasure Chart} (hβ : Tendsto β atTop (𝓝 2))
    (hr : Tendsto ρ atTop (𝓝 ν)) (L : ℝ) :
    Tendsto (fun i => atLength (β i) L (ρ i)) atTop (𝓝 (atLength 2 L ν)) := by
  have hc : Tendsto (fun i => coefficients (β i) L) atTop (𝓝 (coefficients 2 L)) := by
    have hq : Tendsto (fun i => boundaryCharge (β i)) atTop (𝓝 (boundaryCharge 2)) :=
      (tendsto_const_nhds.div hβ (by norm_num)).add (hβ.div_const 2)
    exact (tendsto_const_nhds.div hq (by norm_num [boundaryCharge])).prodMk_nhds
      ((tendsto_const_nhds.div hβ (by norm_num)).mul_const _)
  apply ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ _ (put_cont L)
  exact ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    ((continuous_diracProba.continuousAt.tendsto.comp hc).prodMk_nhds hr)

def centerShift (β : ℝ) (k : ℝ≥0) (z : Chart) : Chart :=
  (z.1 - (2 / β * Real.log k) • localCode oneImage,z.2)

theorem centerShift_cont (β : ℝ) (k : ℝ≥0) : Continuous (centerShift β k) :=
  (continuous_fst.sub continuous_const).prodMk continuous_snd

def centered (β : ℝ) (k : ℝ≥0) (ν : ProbabilityMeasure Chart) : ProbabilityMeasure Chart :=
  ν.map (centerShift_cont β k).measurable.aemeasurable

theorem length_change (β : ℝ) {L : ℝ} (hL : 0 < L) {k : ℝ≥0} (hk : 0 < k) (z : Chart) :
    increase k (putLength (L/k) (coefficients β (L/k),z)) =
      putLength L (coefficients β L,centerShift β k z) := by
  have hk' : 0 < (k : ℝ) := hk
  apply Prod.ext
  · simp only [increase,putLength,coefficients,centerShift,Real.log_div hL.ne' hk'.ne',
      mul_sub]
    congr 1
    module
  · change k • ((L/(k:ℝ)).toNNReal • z.2.toFiniteMeasure) = L.toNNReal • z.2.toFiniteMeasure
    rw [smul_smul,show k * (L/(k:ℝ)).toNNReal = L.toNNReal by
      apply NNReal.eq
      rw [NNReal.coe_mul,Real.coe_toNNReal',Real.coe_toNNReal',max_eq_left (div_pos hL hk').le,max_eq_left hL.le,
        mul_div_cancel₀ _ hk'.ne']]

theorem put_meas (β L : ℝ) :
    Measurable (fun x => putLength L (coefficients β L,x)) :=
  (put_cont L).measurable.comp measurable_prodMk_left

theorem adjusted_eq (t : Triple) {T : FieldView} (ht : Measurable T)
    {ρ : Disks} {β : ℝ} {ν : ProbabilityMeasure Chart}
    (hs : ∀ L, 0 < L → selected t ht ρ L = atLength β L ν)
    {k : ℝ≥0} (hk : 0 < k) {L : ℝ} (hL : 0 < L) :
    adjusted t ht ρ k L = atLength β L (centered β k ν) := by
  apply Subtype.ext
  rw [ProbabilityMeasure.val_eq_to_measure,ProbabilityMeasure.val_eq_to_measure,
    adjusted,ProbabilityMeasure.toMeasure_map,hs (L/(k:ℝ)) (div_pos hL hk),atLength_eval,
    atLength_eval,centered,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (increase_cont k).measurable
      (put_meas β _),
    Measure.map_map (put_meas β _)
      (centerShift_cont β k).measurable]
  exact congrArg (fun f => ν.toMeasure.map f) (funext (length_change β hL hk))

end DiskDet.TripleAction

open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction
open MobiusChart CriticalLocalization PerimeterDraw Sobolev UniformEmbedding
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
attribute [local instance] perimeter_countable perimeter_pseudo

open ModeChange NearCritical SequenceLaw
attribute [local instance] ModeChange.TranslationTail.boundarySecondCountable
  ModeChange.TranslationTail.boundaryBorel

theorem dilation_cont : Continuous (fun x : ℝ≥0 × Perimeter => dilate x.1 x.2) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  change Tendsto (fun y : ℝ≥0 × Perimeter => y.1 • finite y.2) (𝓝 x)
    (𝓝 (x.1 • finite x.2))
  apply FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mpr
  intro f
  simp only [FiniteMeasure.smul_testAgainstNN_apply,smul_eq_mul]
  exact (continuous_fst.tendsto _).mul
    (((FiniteMeasure.continuous_testAgainstNN_eval f).comp continuous_snd).tendsto _)

def asPerimeter (v : ProbabilityMeasure BoundaryPoint) : Perimeter := v.toFiniteMeasure

theorem length_measurable (β : ℝ) :
    Measurable (fun z : Parameters × Chart => putLength z.1.1 (coefficients β z.1.1,z.2)) := by
  have hv : Measurable (fun z : Parameters × Chart => asPerimeter z.2.2) :=
    (show Continuous asPerimeter from ProbabilityMeasure.toFiniteMeasure_continuous).measurable.comp
        measurable_snd.snd
  apply Measurable.prodMk
  · simp only [coefficients]
    fun_prop
  · exact dilation_cont.measurable.comp (measurable_fst.fst.real_toNNReal.prodMk hv)

def chartSlice (t : Triple) {T : FieldView} (ht : Measurable T)
    (ν : ProbabilityMeasure Chart) (u : Parameters) : ProbabilityMeasure State :=
  (atLength 2 u.1 ν).map (embed_meas t ht u.2).aemeasurable

theorem chart_meas (t : Triple) {T : FieldView} (ht : Measurable T)
    (ν : ProbabilityMeasure Chart) : Measurable (chartSlice t ht ν) := by
  let D := fun z : Parameters × Chart => putLength z.1.1 (coefficients 2 z.1.1,z.2)
  let E := fun z : Parameters × Chart => embed t T z.1.2 (D z)
  have hD : Measurable D := length_measurable 2
  have hpush : Measurable (fun z : Triple × Perimeter => push t z.1 z.2) :=
    (push_cont continuous_const continuous_fst continuous_snd).measurable
  have hE : Measurable E :=
    ((ht.comp (hD.fst.prodMk ((pre_cont t t).measurable.comp measurable_fst.snd))).prodMk
      (hpush.comp (measurable_fst.snd.prodMk hD.snd))).prodMk measurable_fst.snd
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have he (u : Parameters) : (chartSlice t ht ν u).toMeasure s =
      ∫⁻ x, (s.indicator (fun _ => (1 : ℝ≥0∞))) (E (u,x)) ∂ν.toMeasure := by
    rw [chartSlice,ProbabilityMeasure.toMeasure_map,atLength_eval,
      Measure.map_map (embed_meas t ht _) (put_meas 2 _),
      ← lintegral_indicator_one hs]
    exact lintegral_map (measurable_const.indicator hs)
      (show Measurable (fun x => E (u,x)) from hE.comp measurable_prodMk_left)
  change Measurable (fun u => (chartSlice t ht ν u).toMeasure s)
  simp_rw [he]
  exact ((measurable_const.indicator hs).comp hE).lintegral_prod_right'

theorem pointwise_limit (t : Triple) {T : FieldView} (ht : Measurable T)
    (ha : ActionLaw t T) (hc : ∀ g, Continuous (fun x => T (x,g)))
    {ρ : ℕ → Disks} {β : ℕ → ℝ} {k : ℕ → ℝ≥0}
    {σ : ℕ → ProbabilityMeasure Chart} {ν : ProbabilityMeasure Chart}
    (hβ : Tendsto β atTop (𝓝 2)) (hk : ∀ i, 0 < k i)
    (hs : ∀ i L, 0 < L → selected t ht (ρ i) L = atLength (β i) L (σ i))
    (hl : Tendsto (fun i => centered (β i) (k i) (σ i)) atTop (𝓝 ν))
    (u : Parameters) (hu : 0 < u.1) :
    Tendsto (fun i => transport (k i) (slice t (fieldView_meas ht) (ρ i)) u)
      atTop (𝓝 (chartSlice t ht ν u)) := by
  have he (i : ℕ) : transport (k i) (slice t (fieldView_meas ht) (ρ i)) u =
      (atLength (β i) u.1 (centered (β i) (k i) (σ i))).map
        (embed_meas t ht u.2).aemeasurable := by
    apply Subtype.ext
    rw [ProbabilityMeasure.val_eq_to_measure,ProbabilityMeasure.val_eq_to_measure,
      transported_slice t ht ha,adjusted_eq t ht (hs i) (hk i) hu,ProbabilityMeasure.toMeasure_map]
  simp_rw [he]
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (atLength_limit hβ hl u.1) (embed_cont t hc u.2)

end DiskDet.TripleAction

open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction
open MobiusChart CriticalLocalization PerimeterDraw Sobolev UniformEmbedding
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
attribute [local instance] perimeter_countable perimeter_pseudo

open ModeChange NearCritical SequenceLaw
attribute [local instance] ModeChange.TranslationTail.boundarySecondCountable
  ModeChange.TranslationTail.boundaryBorel

theorem centered_harmonic (β : ℝ) (k : ℝ≥0) {σ : ProbabilityMeasure Chart}
    (h : ∀ᵐ z ∂σ.toMeasure, LocalHarmonic z.1) :
    ∀ᵐ z ∂(centered β k σ).toMeasure, LocalHarmonic z.1 := by
  rw [centered,ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff (centerShift_cont β k).measurable.aemeasurable
    (isClosed_localHarmonic.preimage continuous_fst).measurableSet).mpr
  filter_upwards [h] with z hz
  change LocalHarmonic (z.1 - (2 / β * Real.log k) • localCode oneImage)
  intro s
  rw [map_sub,map_smul,hz s,(localHarmonic_code oneImage).mpr weakHarmonic_one s,
    smul_zero,sub_zero]

def total (x : Pair) : ℝ := (finite x.2).mass

theorem total_cont : Continuous total :=
  NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp
    (show Continuous (fun x : Pair => finite x.2) from continuous_snd))

theorem length_total (β : ℝ) (ν : ProbabilityMeasure Chart) {L : ℝ} (hl : 0 < L) :
    ∀ᵐ x ∂(atLength β L ν).toMeasure, total x = L := by
  rw [atLength_eval]
  apply (ae_map_iff (put_meas β L).aemeasurable
    (isClosed_eq total_cont continuous_const).measurableSet).mpr
  refine ae_of_all _ fun x => ?_
  change (((L.toNNReal • x.2.toFiniteMeasure).mass : ℝ≥0) : ℝ) = L
  rw [FiniteMeasure.mass,FiniteMeasure.smul_apply,smul_eq_mul]
  change ((L.toNNReal * x.2.toFiniteMeasure.mass : ℝ≥0) : ℝ) = L
  rw [ProbabilityMeasure.mass_toFiniteMeasure,mul_one,Real.coe_toNNReal',max_eq_left hl.le]

theorem mass_from_selected (t : Triple) {T : FieldView} (ht : Measurable T)
    {ρ : Disks} {β : ℝ} {ν : ProbabilityMeasure Chart}
    (hs : ∀ L, 0 < L → selected t ht ρ L = atLength β L ν) : fixedMass ρ := by
  intro L hL
  have hv := length_total β ν hL
  rw [← hs L hL,selected,ProbabilityMeasure.toMeasure_map] at hv
  have he : (samples (ρ L)).toMeasure.map Prod.fst = (ρ L).toMeasure :=
    Measure.fst_compProd _ (iid.comap Prod.snd measurable_snd)
  rw [← he]
  change ∀ᵐ x ∂(samples (ρ L)).toMeasure.map Prod.fst, total x = L
  apply (ae_map_iff measurable_fst.aemeasurable
    (isClosed_eq total_cont continuous_const).measurableSet).mpr
  filter_upwards [ae_of_ae_map (select_meas t ht).aemeasurable hv] with z hz
  change ((finite (push (cyclic t z.2) t z.1.2)).mass : ℝ) = L at hz
  rw [push_mass] at hz
  exact hz

def twoDraws : Kernel Pair (Boundary × Boundary) :=
  (draw.prod draw).comap Prod.snd measurable_snd

instance twoDraws_markov : IsMarkovKernel twoDraws := by unfold twoDraws; infer_instance

def separatedDraws (ρ : Disks) : Prop :=
  ∀ L, 0 < L → ∀ᵐ z ∂(ρ L).toMeasure ⊗ₘ twoDraws, z.2.1 ≠ z.2.2

theorem diffuse_from_draws {ρ : Disks} (hd : separatedDraws ρ) : diffuse ρ := by
  intro L hL
  filter_upwards [Measure.ae_ae_of_ae_compProd (hd L hL)] with x hx
  change ∀ᵐ z ∂(draw.prod draw) x.2, z.1 ≠ z.2 at hx
  rw [Kernel.prod_apply] at hx
  letI : SecondCountableTopology Boundary :=
    (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
  have ha := (ChartLimit.noAtoms_iff_two_marks (draw x.2)).mpr hx
  by_cases hν : finite x.2 = 0
  · rw [hν]; exact ⟨fun _ => rfl⟩
  have he : length x.2 = length x.2 univ • draw x.2 := by
    rw [draw_positive hν,smul_smul,ENNReal.mul_inv_cancel _ (measure_ne_top _ _),one_smul]
    rw [length_mass,← FiniteMeasure.ennreal_mass,Ne,ENNReal.coe_eq_zero]
    exact (finite x.2).mass_nonzero_iff.mpr hν
  constructor
  intro z
  rw [← back,Measure.map_apply rim.symm.continuous.measurable (measurableSet_singleton z),
    show rim.symm ⁻¹' {z} = {rim z} by ext w; exact rim.symm.apply_eq_iff_eq_symm_apply,
    he,Measure.smul_apply,measure_singleton,smul_zero]

end DiskDet.TripleAction

open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction
open MobiusChart CriticalLocalization PerimeterDraw Sobolev UniformEmbedding
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
attribute [local instance] perimeter_countable perimeter_pseudo

open ModeChange NearCritical SequenceLaw TwoCharge
attribute [local instance] ModeChange.TranslationTail.boundarySecondCountable
  ModeChange.TranslationTail.boundaryBorel

def criticalScale (β : ℝ) : ℝ≥0 := (1 / (2 * (2 - β))).toNNReal

theorem criticalScale_pos {β : ℝ} (h : β < 2) : 0 < criticalScale β :=
  Real.toNNReal_pos.mpr (one_div_pos.mpr (mul_pos two_pos (sub_pos.mpr h)))

def criticalMixture (t : Triple) {T : FieldView} (ht : Measurable T)
    (ν : ProbabilityMeasure Chart) (a : ℝ) : Measure State :=
  family (chart_meas t ht ν) ∘ₘ ((perimeterLaw a 3).prod (inverseHaar t))

/-- Reduction of Appendix B to the unmarked harmonic identity, identification
of the representative, the field action and the two underlying limits.
The chart convergence input concerns the *unseparated* field. -/
theorem from_unmarked (B₀ : SmoothBasis) (t : Triple)
    {T : FieldView} (ht : Measurable T) (hact : ActionLaw t T)
    (hc : ∀ g, Continuous (fun x => T (x,g)))
    {β : ℕ → ℝ} (hb : ∀ i, 0 < β i) (hsub : ∀ i, β i < 2) (hβ : Tendsto β atTop (𝓝 2))
    {J : ℕ → H0 → Perimeter} {K : H0 → Perimeter}
    (hJ : ∀ i, Measurable (J i)) (hK : Measurable K)
    (hj : ∀ i, ShiftLaw (boundaryCharge (β i)) (speed (boundaryCharge (β i)) (β i)) (J i))
    (hk : ShiftLaw 2 2 K)
    (h : CriticalLength.InProbability (source 1)
      (fun i y => dilate (criticalScale (β i)) (J i (common (boundaryCharge (β i)) 0 y)))
      (fun y => K (common 2 0 y)))
    (ha : ∀ᵐ y ∂source 1, finite (K (common 2 0 y)) ≠ 0 ∧
      NoAtoms (finite (K (common 2 0 y))).toMeasure)
    {ρ : ℕ → Disks} (hr : ∀ i, Measurable (ρ i))
    (hd : ∀ i, separatedDraws (ρ i))
    {σ : ℕ → ProbabilityMeasure Chart} {μ : ProbabilityMeasure Chart}
    (hs : ∀ i L, 0 < L → selected t ht (ρ i) L = atLength (β i) L (σ i))
    (hh : ∀ i, ∀ᵐ z ∂(σ i).toMeasure, LocalHarmonic z.1)
    (hl : Tendsto (fun i => combined B₀ localCode
      (centered (β i) (criticalScale (β i)) (σ i))) atTop (𝓝 μ))
    (C : ℕ → ℝ) (hC : ∀ i, 0 < C i)
    (he : ∀ i, Unmarked t (fieldView T) (ρ i)
      (((constantLaw (boundaryCharge (β i))).prod (source (boundaryCharge (β i)))).map
        (readPair (J i))) (C i) (2 + 4/(β i)^2)) :
    ∃ (ν : ProbabilityMeasure Chart) (a : ℝ), 0 < a ∧
      μ = combined B₀ localCode ν ∧ (∀ᵐ z ∂ν.toMeasure, LocalHarmonic z.1) ∧
      Tendsto (fun i => C i * (criticalScale (β i) : ℝ) ^
        (2 * boundaryCharge (β i) / β i)) atTop (𝓝 a) ∧
      leftLaw t 2 hK = criticalMixture t ht ν a ∧
      ∀ (B : SmoothBasis) (p : ℝ), 0 < p →
        (diskLaw B p 2).map (fullPair B K) =
          ((((criticalMixture t ht ν a).map Prod.fst).prod
            (gaussianLaw B.e).toMeasure).map (addBulk p)) := by
  have hm (i : ℕ) := mass_from_selected t ht (hs i)
  have hhc (i : ℕ) := centered_harmonic (β i) (criticalScale (β i)) (hh i)
  obtain ⟨ν,hν,_,heq,hlim,_⟩ := local_split B₀ hhc hl
  have hpos (i : ℕ) := criticalScale_pos (hsub i)
  have hmarked (i : ℕ) := marked_embedding t (fieldView_meas ht) (hr i) (hm i) (diffuse_from_draws (hd i))
    (boundaryCharge (β i)) (hJ i) (C := C i) (p := 2 + 4/(β i)^2)
    (by rw [left_marginal]; exact he i)
  have hup := (base_positive (inverseHaar t)).mono
    (fun u hu => pointwise_limit t ht hact hc hβ hpos hs hlim u hu)
  obtain ⟨a,hap,hal,hae,hfull⟩ := critical_from_unscaled B₀ t hb hβ
    (fun i => criticalScale (β i)) hpos hJ hK hj hk h ha (inverseHaar t)
    (fun i => measurable_slice t (fieldView_meas ht) (hr i)) (chart_meas t ht ν)
    (fun i => slice_parameters t (fieldView_meas ht) (hm i)) hup C hC hmarked
  exact ⟨ν,a,hap,heq,hν,hal,hae,hfull⟩

end DiskDet.TripleAction

end
end
end
end
end
end
end
end
end
end
end
