import DiskDet.StripTwoPoles
import DiskDet.StripProjectedLimit

/-! Reattach the unconstrained drifted radial part on every band. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Strip
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

open Sobolev ModeChange MobiusChart CriticalLocalization PerimeterDraw NearCritical
open UniformEmbedding SequenceLaw TwoCharge CriticalLength
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open scoped BoundedContinuousFunction
namespace Radius
variable {W : Type*} [MeasurableSpace W]

namespace Fixed
open Semicircle Real DiameterGreen.Grid
variable (A : SmoothBasis) {a b r s : ℝ}
local notation "B" => BoundaryPoint
local notation "Ω" => FreeSample

theorem boundary_offset {u : B} (hu : regular u) :
    CayleyKernel.offset u.val = Radius.jac u.val - |time u.val| := by
  unfold CayleyKernel.offset Radius.jac time
  rcases le_total ‖1-u.val‖ ‖1+u.val‖ with h|h
  · rw [max_eq_right h,abs_of_nonneg (sub_nonneg.mpr
      (Real.log_le_log (norm_pos_iff.mpr hu.2) h))]
    ring
  · rw [max_eq_left h,abs_of_nonpos (sub_nonpos.mpr
      (Real.log_le_log (norm_pos_iff.mpr hu.1) h))]
    ring

def poleWeight (a c : ℝ) (u : B) :=
  ENNReal.ofReal (exp (a/2*(a * Radius.jac u.val + drift a * CayleyKernel.offset u.val + c)))

theorem poleWeight_meas (a c : ℝ) : Measurable (poleWeight a c) := by
  unfold poleWeight Radius.jac CayleyKernel.offset
  fun_prop

namespace Projection
variable (p : Projection)

def freeRadial (a c : ℝ) (k : ℕ) (x : Ω) (u : B) :=
  ENNReal.ofReal (exp (a/2 * (p.path x (stopped k u) - drift a * |stopped k u| + c)))

theorem freeRadial_meas (a c : ℝ) (k : ℕ) (x : Ω) :
    Measurable (p.freeRadial a c k x) := by
  have h := stopped_cont k
  exact (measurable_const.mul ((((p.path x).continuous.comp h).measurable.sub
    (measurable_const.mul h.measurable.abs)).add measurable_const)).exp.ennreal_ofReal

theorem insertion_weight (ha : a ∈ Ioo (0:ℝ) 2) (c : ℝ) (k : ℕ) (x : Ω) {u : B}
    (hs : side k u) :
    (p.multiplierAt a k x u : ℝ≥0∞) * p.freeRadial a c k x u =
      gauge p.basis a x * poleWeight a c u := by
  have h := p.agree ha k x hs
  have hr : regular u := ⟨hs.1,hs.2.1⟩
  have he : p.freeRadial a c k x u = ENNReal.ofReal (exp (a/2 * p.path x (stopped k u))) *
      ENNReal.ofReal (exp (a/2 * (-drift a * |time u.val| + c))) := by
    rw [freeRadial,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,stopped_eq hs]
    congr 2
    ring
  rw [he,← mul_assoc,h,mul_assoc,Fixed.weight,poleWeight,← ENNReal.ofReal_mul (exp_pos _).le,
    ← exp_add,boundary_offset hr,drift_eq]
  congr 3
  ring

theorem all_pieces (a : ℝ) (d : Source) (k : ℕ) (x : Ω) :
    (p.lateral a d).part k x = (((d.value x).toMeasure.map rim.symm).restrict
      {u | side k u}).withDensity (fun u => p.multiplierAt a k x u) := by
  rw [p.lateral_eq]
  change (band k (d.value x)).toMeasure.withDensity (fun u => p.multiplierAt a k x u) = _
  rw [band,FiniteMeasure.restrict_measure_eq,FiniteMeasure.toMeasure_map]


def bandLength (ha : a ∈ Ioo (0:ℝ) 2) (c : ℝ) (k : ℕ) (x : Ω) :=
  ((p.lateral a (low ha)).part k x).withDensity (p.freeRadial a c k x)

def transformed (ha : a ∈ Ioo (0:ℝ) 2) (c : ℝ) (x : Ω) :=
  ((pinned p.basis ha x).map rim.symm).withDensity (poleWeight a c)

theorem bandLength_eq (ha : a ∈ Ioo (0:ℝ) 2) (c : ℝ) (k : ℕ) (x : Ω) :
    p.bandLength ha c k x = (p.transformed ha c x).restrict {u | side k u} := by
  have hf : Measurable (fun u => (p.multiplierAt a k x u : ℝ≥0∞)) :=
    (tilt k (fullMean p.basis 0 1 x) (p.path x) a).continuous.measurable.coe_nnreal_ennreal
  rw [bandLength,p.all_pieces,← withDensity_mul _ hf (p.freeRadial_meas a c k x)]
  ext E he
  rw [withDensity_apply _ he,Measure.restrict_restrict he,Measure.restrict_apply he,
    transformed,withDensity_apply _ (he.inter (side_meas k)),p.pin_scale ha x,
    Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul,
    ← lintegral_const_mul _ (poleWeight_meas a c)]
  exact lintegral_congr_ae ((ae_restrict_mem (he.inter (side_meas k))).mono
    fun _ hu => p.insertion_weight ha c k x hu.2)


theorem sides_disjoint : Pairwise (Function.onFun Disjoint (fun k => {u | side k u})) := by
  intro j k h
  apply Set.disjoint_left.mpr
  intro u hj hk
  have he (l : ℕ) (hl : side l u) : ⌊|time u.val|⌋₊ = l :=
    (Nat.floor_eq_iff (abs_nonneg _)).mpr hl.2.2
  exact h ((he j hj).symm.trans (he k hk))

theorem sides_cover : (⋃ k : ℕ, {u | side k u}) = {u | regular u} := by
  ext u
  simp only [mem_iUnion,mem_setOf_eq]
  exact ⟨fun ⟨_,hs⟩ => ⟨hs.1,hs.2.1⟩,
    fun hu => ⟨⌊|time u.val|⌋₊,hu.1,hu.2,Nat.floor_le (abs_nonneg _),Nat.lt_floor_add_one _⟩⟩

def freeLength (ha : a ∈ Ioo (0:ℝ) 2) (c : ℝ) (x : Ω) :=
  Measure.sum fun k => p.bandLength ha c k x

theorem freeLength_eq (ha : a ∈ Ioo (0:ℝ) 2) :
    ∀ᵐ x ∂freeSource, ∀ c, p.freeLength ha c x = p.transformed ha c x := by
  filter_upwards [Semicircle.length_properties ha] with x hx
  intro c
  rw [freeLength,Measure.sum_congr (fun k => p.bandLength_eq ha c k x),
    ← Measure.restrict_iUnion sides_disjoint side_meas,sides_cover]
  apply Measure.restrict_eq_self_of_ae_mem
  apply (withDensity_absolutelyContinuous _ _).ae_le
  apply ae_iff.mpr
  change ((pinned p.basis ha x).map rim.symm) {u | ¬regular u} = 0
  letI := hx.2.1
  rw [Measure.map_apply rim.symm.continuous.measurable ends_finite.measurableSet,
    pinned,Measure.smul_apply,smul_eq_mul,(ends_finite.preimage
      rim.symm.injective.injOn).measure_zero, mul_zero]

end Projection

end Fixed
end Radius
end DiskDet.TripleAction.Strip
