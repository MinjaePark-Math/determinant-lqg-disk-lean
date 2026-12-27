import DiskDet.CircleShift

/-! # Moving the actual inserted circle measure to the affine harmonic coordinates -/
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

open UniformEmbedding ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Barrier

namespace Shift

open ModeChange ModeChange.Subcritical
open ModeChange.TranslationTail (poly continuous_poly)

abbrev Rim := TranslationTail.Boundary

def rim (z : Boundary) : Rim := ⟨z.val,mem_sphere_zero_iff_norm.mpr z.property⟩

theorem rim_meas : Measurable rim :=
  (show Continuous rim from continuous_subtype_val.subtype_mk _).measurable

def inverseAffine (q a : ℝ) (x : ℕ → ℝ) := fun j => q * (x j - Subcritical.mean q a j)

theorem inverse_meas (q a : ℝ) : Measurable (inverseAffine q a) := by
  unfold inverseAffine
  fun_prop

theorem left_inverse {q : ℝ} (hq : 0 < q) (a : ℝ) (x : ℕ → ℝ) :
    inverseAffine q a (affine q a x) = x := by
  funext j
  rw [inverseAffine,affine,add_sub_cancel_right,mul_inv_cancel_left₀ hq.ne']

theorem recover_std {q : ℝ} (hq : 0 < q) (a : ℝ) :
    MeasurePreserving (inverseAffine q a) (base q a) Pstd := by
  refine ⟨inverse_meas _ _,?_⟩
  rw [← standard_to_base,Measure.map_map (inverse_meas _ _) (measurable_affine _ _),
    show inverseAffine q a ∘ affine q a = id from funext (left_inverse hq a),Measure.map_id]

theorem move_affine (q a : ℝ) (n : ℕ) (u x : ℕ → ℝ) :
    inverseAffine q a (Subcritical.shift n u x) =
      Subcritical.shift n (fun j => q * u j) (inverseAffine q a x) := by
  funext j
  unfold inverseAffine Subcritical.shift
  split <;> ring

variable (q a : ℝ) (C : (ℕ → ℝ) → FiniteMeasure Boundary)
  (hm : Measurable (fun x => (C x : Measure Boundary)))

def insertedKernel : Kernel (ℕ → ℝ) Rim :=
  ⟨fun x => (Insert.rawLength a (C (inverseAffine q a x))).map rim,
    (Measure.measurable_map rim rim_meas).comp
      ((Insert.raw_meas a).comp (hm.comp (inverse_meas _ _)))⟩

theorem kernel_mass (x : ℕ → ℝ) :
    insertedKernel q a C hm x univ = Insert.perimeter a C (inverseAffine q a x) := by
  change ((Insert.rawLength a _).map rim) univ = _
  rw [Measure.map_apply rim_meas MeasurableSet.univ,preimage_univ]
  rfl

theorem kernel_moment (hq : 0 < q)
    (hi : Integrable (Insert.moment a C) Pstd) :
    Integrable (fun x => (insertedKernel q a C hm x univ).toReal ^ (4/a^2 - 2 : ℝ))
      (base q a) := by
  simp_rw [kernel_mass]
  exact (recover_std hq a).integrable_comp_of_integrable hi

theorem kernel_good (hq : 0 < q)
    (hp : ∀ᵐ x ∂Pstd, 0 < Insert.perimeter a C x ∧ Insert.perimeter a C x < ⊤) :
    ∀ᵐ x ∂base q a, x ∈ KernelLength.good (insertedKernel q a C hm) := by
  filter_upwards [(recover_std hq a).quasiMeasurePreserving.ae hp] with x hx
  rw [KernelLength.good,mem_setOf_eq,kernel_mass]
  exact ⟨hx.1.ne',hx.2.ne⟩

end Shift

end Barrier

end Chart
end DiskDet.Sobolev

