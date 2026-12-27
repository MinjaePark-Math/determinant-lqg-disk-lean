import DiskDet.StripJacobian

/-! Each strip clock level cuts the circle in finitely many points. -/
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
open Real
local notation "B" => BoundaryPoint

def regular (u : B) := 1 + u.val ≠ 0 ∧ 1 - u.val ≠ 0

theorem norm_square (u : B) : Complex.normSq u.val = 1 := by
  rw [← Complex.sq_norm,mem_sphere_zero_iff_norm.mp u.property,one_pow]

theorem real_equal {u v : B} (hu : regular u) (hv : regular v)
    (ht : time u.val = time v.val) : u.val.re = v.val.re := by
  have eq1 : ‖1+u.val‖ * ‖1-v.val‖ = ‖1+v.val‖ * ‖1-u.val‖ := by
    have up := norm_pos_iff.mpr hu.1
    have un := norm_pos_iff.mpr hu.2
    have vp := norm_pos_iff.mpr hv.1
    have vn := norm_pos_iff.mpr hv.2
    apply log_injOn_pos (mul_pos up vn) (mul_pos vp un)
    rw [log_mul up.ne' vn.ne',log_mul vp.ne' un.ne']
    unfold time at ht
    linarith
  have eq2 := congrArg (fun x : ℝ => x^2) eq1
  simp only [mul_pow,Complex.sq_norm,Complex.normSq_add,Complex.normSq_sub,
    norm_square,Complex.normSq_one,one_mul,Complex.conj_re] at eq2
  linarith

theorem level_finite (t : ℝ) : Set.Finite {u : B | regular u ∧ time u.val = t} := by
  let f : B → Bool := fun u => decide (0 ≤ u.val.im)
  refine Set.Finite.of_injOn (mapsTo_univ f _) ?_ finite_univ
  intro u hu v hv he
  have hr := real_equal hu.1 hv.1 (hu.2.trans hv.2.symm)
  have h : 0 ≤ u.val.im ↔ 0 ≤ v.val.im := by simpa [f] using he
  have hx := (norm_square u).trans (norm_square v).symm
  rw [Complex.normSq_apply,Complex.normSq_apply,hr] at hx
  apply Subtype.ext
  refine Complex.ext hr ?_
  by_cases hp : 0 ≤ u.val.im
  · nlinarith [h.mp hp]
  · nlinarith [lt_of_not_ge hp,lt_of_not_ge (mt h.mpr hp)]

theorem abs_level (t : ℝ) : Set.Finite {u : B | regular u ∧ |time u.val| = t} := by
  refine ((level_finite t).union (level_finite (-t))).subset ?_
  intro u hu
  rcases le_total 0 (time u.val) with h|h
  · exact Or.inl ⟨hu.1,(abs_of_nonneg h).symm.trans hu.2⟩
  · exact Or.inr ⟨hu.1,by rw [← hu.2,abs_of_nonpos h,neg_neg]⟩

theorem ends_finite : Set.Finite {u : B | ¬regular u} := by
  refine Set.Finite.of_finite_image (f := fun u : B => u.val)
    ((Set.finite_singleton (1:ℂ) |>.insert (-1)).subset ?_) Subtype.val_injective.injOn
  rintro _ ⟨u,hu,rfl⟩
  change ¬regular u at hu
  unfold regular at hu
  simp only [mem_insert_iff,mem_singleton_iff]
  by_cases hp : 1+u.val = 0
  · left; linear_combination hp
  · exact Or.inr (sub_eq_zero.mp (not_not.mp (fun hm => hu ⟨hp,hm⟩))).symm

end Fixed
end Radius
end DiskDet.TripleAction.Strip
