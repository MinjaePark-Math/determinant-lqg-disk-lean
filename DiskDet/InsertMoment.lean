import DiskDet.InsertExpectation
import DiskDet.Boundary

/-! # The disk bias in the range controlled by the first moment -/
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

namespace Insert

def moment (a : ℝ) (C : (ℕ → ℝ) → FiniteMeasure Boundary) (x : ℕ → ℝ) :=
  (perimeter a C x).toReal ^ (4/a^2 - 2 : ℝ)

theorem moment_meas (a : ℝ) {C : (ℕ → ℝ) → FiniteMeasure Boundary}
    (hm : Measurable (fun x => (C x : Measure Boundary))) : Measurable (moment a C) :=
  (perimeter_meas a hm).ennreal_toReal.pow_const _

theorem unit_power {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    x ^ r ≤ 1 + x := by
  rcases le_total x 1 with h|h
  · exact (Real.rpow_le_one hx h hr).trans (le_add_of_nonneg_right hx)
  · apply le_trans (Real.rpow_le_rpow_of_exponent_le h hr')
    rw [Real.rpow_one]
    linarith

theorem moment_bound {a : ℝ} (ha : 0 < a) (hlo : 4/3 ≤ a^2) (hhi : a^2 ≤ 2)
    (C : (ℕ → ℝ) → FiniteMeasure Boundary) (x : ℕ → ℝ) :
    ENNReal.ofReal (moment a C x) ≤ 1 + perimeter a C x := by
  have hp : 0 < a^2 := by positivity
  have h₁ : 0 ≤ 4/a^2 - 2 := sub_nonneg.mpr ((le_div_iff₀ hp).mpr (by linarith))
  have h₂ : 4/a^2 - 2 ≤ 1 := sub_le_iff_le_add.mpr ((div_le_iff₀ hp).mpr (by linarith))
  apply (ENNReal.ofReal_le_ofReal (unit_power ENNReal.toReal_nonneg h₁ h₂)).trans
  rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,ENNReal.ofReal_one]
  exact add_le_add le_rfl ENNReal.ofReal_toReal_le

theorem moment_finite {a : ℝ} (ha : 0 < a) (hlo : 4/3 ≤ a^2) (hhi : a^2 ≤ 2)
    {C : (ℕ → ℝ) → FiniteMeasure Boundary}
    (hm : Measurable (fun x => (C x : Measure Boundary)))
    (he : (Pstd).bind (fun x => (C x : Measure Boundary)) = arcLaw) :
    (∫⁻ x, ENNReal.ofReal (moment a C x) ∂Pstd) ≠ ⊤ := by
  rcases hhi.eq_or_lt with h|h
  · have hr : 4/a^2 - 2 = 0 := by rw [h]; norm_num
    simp [moment,hr]
  apply ne_top_of_le_ne_top _ (lintegral_mono (μ := Pstd) (moment_bound ha hlo h.le C))
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,one_mul,
    mean_perimeter a hm he]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,arc_jac ha h⟩

theorem moment_integrable {a : ℝ} (ha : 0 < a) (hlo : 4/3 ≤ a^2) (hhi : a^2 ≤ 2)
    {C : (ℕ → ℝ) → FiniteMeasure Boundary}
    (hm : Measurable (fun x => (C x : Measure Boundary)))
    (he : (Pstd).bind (fun x => (C x : Measure Boundary)) = arcLaw) :
    Integrable (moment a C) Pstd :=
  (lintegral_ofReal_ne_top_iff_integrable (moment_meas a hm).aestronglyMeasurable
    (ae_of_all _ fun _ => Real.rpow_nonneg ENNReal.toReal_nonneg _)).mp
    (moment_finite ha hlo hhi hm he)

end Insert

end Barrier

end Chart
end DiskDet.Sobolev

