import DiskDet.CircleShift

/-! # Finite harmonic shift covariance of the limiting circle measure -/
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

def family (a : ℝ) (n : ℕ) (u : ℕ → ℝ) (f : BTest) : C(ℝ × Boundary, ℝ≥0) :=
  ⟨fun w => (Real.exp (a/2 * poly n u (w.1*w.2.val))).toNNReal * f w.2,by
    have := continuous_poly n u
    fun_prop⟩

def twisted (a : ℝ) (n : ℕ) (u : ℕ → ℝ) (f : BTest) (r : ℝ) : BTest :=
  ContinuousMap.isometryEquivBoundedOfCompact _ _ ((family a n u f).curry r)

theorem continuous_twisted (a : ℝ) (n : ℕ) (u : ℕ → ℝ) (f : BTest) :
    Continuous (twisted a n u f) :=
  (ContinuousMap.isometryEquivBoundedOfCompact _ _).continuous.comp
    (family a n u f).curry.continuous

theorem twisted_val (a r : ℝ) (n : ℕ) (u : ℕ → ℝ) (f : BTest) (M : FiniteMeasure Boundary) :
    (↑(M.testAgainstNN (twisted a n u f r)) : ℝ≥0∞) =
      ∫⁻ z, (f z : ℝ≥0∞) ∂(M : Measure Boundary).withDensity (factor a r n u) := by
  rw [FiniteMeasure.testAgainstNN_coe_eq,lintegral_withDensity_eq_lintegral_mul _
    (factor_meas _ _ _ _) f.continuous.measurable.coe_nnreal_ennreal]
  apply lintegral_congr
  intro z
  change (↑((Real.exp (a/2 * poly n u (r*z.val))).toNNReal * f z) : ℝ≥0∞) = _
  rw [ENNReal.coe_mul]
  rfl

theorem covariance {a : ℝ} {s : ℕ → ℕ} {C : (ℕ → ℝ) → FiniteMeasure Boundary}
    (hs : Tendsto s atTop atTop)
    (hl : ∀ᵐ x ∂Pstd, Tendsto (fun i => approx a (s i) x) atTop (𝓝 (C x)))
    (n : ℕ) (u : ℕ → ℝ) :
    ∀ᵐ x ∂Pstd, (C (Subcritical.shift n u x) : Measure Boundary) =
      (C x : Measure Boundary).withDensity (factor a 1 n u) := by
  filter_upwards [hl,(standard_qmp n u).ae hl,radial_add a n u] with x hx hy he
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro f
  have ht := (continuous_twisted a n u f).continuousAt.tendsto.comp (R_top.comp hs)
  have h := CriticalLength.varying_test hx ht
  have hu := (ENNReal.continuous_coe.tendsto _).comp h
  apply tendsto_nhds_unique (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hy f)
  rw [← twisted_val]
  apply hu.congr'
  filter_upwards with i
  simp only [Function.comp_apply,twisted_val,he]

theorem inserted_covariance {a : ℝ} {s : ℕ → ℕ} {C : (ℕ → ℝ) → FiniteMeasure Boundary}
    (hs : Tendsto s atTop atTop)
    (hl : ∀ᵐ x ∂Pstd, Tendsto (fun i => approx a (s i) x) atTop (𝓝 (C x)))
    (n : ℕ) (u : ℕ → ℝ) :
    ∀ᵐ x ∂Pstd, Insert.rawLength a (C (Subcritical.shift n u x)) =
      (Insert.rawLength a (C x)).withDensity (factor a 1 n u) := by
  filter_upwards [covariance hs hl n u] with x hx
  rw [Insert.rawLength,Insert.rawLength,hx,
    ← withDensity_mul _ (factor_meas _ _ _ _) (Insert.jac_meas a),
    ← withDensity_mul _ (Insert.jac_meas a) (factor_meas _ _ _ _),mul_comm]

end Shift

end Barrier

end Chart
end DiskDet.Sobolev

