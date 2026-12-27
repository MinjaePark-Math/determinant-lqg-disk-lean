import DiskDet.StarFatou

/-! # Finiteness of the full nonnegative range of the perimeter bias -/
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

namespace Star

theorem ceil_degree {a : ℝ} (ha : 0 < a) (hh : a^2 ≤ 2) :
    degree a ⌈4/a^2-2⌉₊ < 1 := by
  have hp : 0 < a^2 := by positivity
  have hr : 0 ≤ 4/a^2 - 2 := sub_nonneg.mpr ((le_div_iff₀ hp).mpr (by linarith))
  have h := Nat.ceil_lt_add_one hr
  have hv : (↑⌈4/a^2-2⌉₊ : ℝ) + 1 < 4/a^2 := by linarith
  unfold degree
  linarith only [(lt_div_iff₀ hp).mp hv]

theorem power_le {r : ℝ} (hr : 0 ≤ r) (x : ℝ≥0∞) :
    ENNReal.ofReal (x.toReal ^ r) ≤ 1 + x ^ ⌈r⌉₊ := by
  rcases le_total x.toReal 1 with h|h
  · apply le_add_right
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one ENNReal.toReal_nonneg h hr)
  · apply le_add_left
    apply (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le h (Nat.le_ceil r))).trans
    rw [Real.rpow_natCast,ENNReal.ofReal_pow ENNReal.toReal_nonneg]
    exact pow_le_pow_left' ENNReal.ofReal_toReal_le _

theorem moment_integrable {a : ℝ} (ha : 0 < a) (hh : a^2 ≤ 2)
    {s : ℕ → ℕ} {C : (ℕ → ℝ) → FiniteMeasure Boundary}
    (hs : Tendsto s atTop atTop)
    (hm : Measurable (fun x => (C x : Measure Boundary)))
    (hl : ∀ᵐ x ∂Pstd, Tendsto (fun i => approx a (s i) x) atTop (𝓝 (C x))) :
    Integrable (Insert.moment a C) Pstd := by
  have hp : 0 < a^2 := by positivity
  have hr : 0 ≤ 4/a^2 - 2 := sub_nonneg.mpr ((le_div_iff₀ hp).mpr (by linarith))
  have hbound := power_bound ha (by nlinarith) ⌈4/a^2-2⌉₊ hs hm hl
  apply (lintegral_ofReal_ne_top_iff_integrable (Insert.moment_meas a hm).aestronglyMeasurable
    (ae_of_all _ fun _ => Real.rpow_nonneg ENNReal.toReal_nonneg _)).mp
  apply ne_top_of_le_ne_top _ (lintegral_mono (μ := Pstd) (fun x =>
    power_le hr (Insert.perimeter a C x)))
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,one_mul]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,ne_top_of_le_ne_top
    (bound_finite ha (ceil_degree ha hh)) hbound⟩

end Star

end Barrier

end Chart
end DiskDet.Sobolev

