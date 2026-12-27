import DiskDet.SeriesShift

/-! # The unshifted radial field grows sublinearly at a fixed point -/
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

theorem upper_excursion {t : ℝ} (ht : 0 < t) (z : Boundary) (k : ℕ) :
    (Pstd) {x | t * scale k < X k x z} ≤
      ENNReal.ofReal (Real.exp (0 - t^2/4 * scale k)) := by
  let A := {x | t * scale k < X k x z}
  let c := Real.exp (0 - t^2/4 * scale k)
  have hm : MeasurableSet A := measurableSet_lt measurable_const (slice (Xmeas k) z)
  have h (x : ℕ → ℝ) : A.indicator (fun _ => (1 : ℝ≥0∞)) x ≤
      ENNReal.ofReal c * ENNReal.ofReal (W t k x z) := by
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx,← ENNReal.ofReal_mul (Real.exp_pos _).le,Weq]
      change t * scale k < X k x z at hx
      rw [← Real.exp_add,ENNReal.one_le_ofReal,Real.one_le_exp_iff]
      nlinarith [mul_pos ht (sub_pos.mpr hx)]
    · simp [hx]
  have h' := lintegral_mono (μ := Pstd) h
  rw [lintegral_indicator hm,setLIntegral_const,one_mul,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,Wmean,mul_one] at h'
  exact h'

theorem upper_eventually {t : ℝ} (ht : 0 < t) (z : Boundary) :
    ∀ᵐ x ∂Pstd, ∀ᶠ k in atTop, X k x z ≤ t * scale k := by
  have hs := lt_of_le_of_lt (ENNReal.tsum_le_tsum (upper_excursion ht z))
    (lt_top_iff_ne_top.mpr (series (t := t^2/4) (by positivity) 0))
  filter_upwards [ae_eventually_notMem hs.ne] with x hx
  filter_upwards [hx] with k hk
  exact le_of_not_gt hk

theorem X_neq (z : Boundary) (k : ℕ) (c : ℝ) : ∀ᵐ x ∂Pstd, X k x z ≠ c := by
  have h := fourier_gaussian (Rpos k) (Rlt k) (Rspec k) z
  haveI := noAtoms_gaussianReal (μ := 0) (v := (2 * scale k).toNNReal)
    (Real.toNNReal_pos.mpr (by have := scale_pos k; positivity)).ne'
  have hz : ((Pstd).map (fun x => X k x z)) {c} = 0 := by
    change ((Pstd).map (fun x => fourier (R k) x z)) {c} = 0
    rw [h]
    exact measure_singleton _
  rw [Measure.map_apply (slice (Xmeas k) z) (measurableSet_singleton _)] at hz
  exact measure_eq_zero_iff_ae_notMem.mp hz

end Barrier

end Chart
end DiskDet.Sobolev

