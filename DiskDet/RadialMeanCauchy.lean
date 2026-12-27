import DiskDet.RadialTestLoss

/-! # Subcritical radial chaos is Cauchy in mean against bounded measurable tests -/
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

variable {f : Boundary → ℝ≥0∞}

theorem dist_estimate (u v : ℝ≥0∞) {ε : ℝ} (h : 0 < ε) :
    edist u.toReal v.toReal ≤ ENNReal.ofReal ε + ENNReal.ofReal ε⁻¹ * gapSq u v := by
  rw [edist_dist,Real.dist_eq,gapSq,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add h.le (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← sub_le_iff_le_add',le_inv_mul_iff₀ h]
  nlinarith [sq_abs (u.toReal-v.toReal),sq_nonneg (ε - |u.toReal-v.toReal|),
    mul_nonneg h.le (abs_nonneg (u.toReal-v.toReal))]

theorem retained_zero {a b : ℝ} (ha : 0 < a) (hab : a < b) {l : ℕ}
    (hl : pairTail a b l ≠ ⊤) (hf : Measurable f) (hf' : ∀ z, f z ≤ 1)
    {s t : ℕ → ℕ} (hs : Tendsto s atTop atTop) (ht : Tendsto t atTop atTop) :
    Tendsto (fun i => ∫⁻ x, edist (retained a b l (s i) f x)
      (retained a b l (t i) f x) ∂Pstd) atTop (𝓝 0) := by
  rw [← limsup_zero]
  apply le_antisymm _ (zero_le _)
  have hpos := ENNReal.tendsto_ofReal
    (show Tendsto (fun n => (scale n)⁻¹) atTop (𝓝 0) from scale_top.inv_tendsto_atTop)
  rw [ENNReal.ofReal_zero] at hpos
  apply ge_of_tendsto hpos
  apply Eventually.of_forall
  intro n
  let ε := (scale n)⁻¹
  have hp : 0 < ε := inv_pos.mpr (scale_pos _)
  have hz := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ε⁻¹) (gap_zero ha hab hl hf hf' hs ht)
    (Or.inr ENNReal.ofReal_ne_top)
  have he := (hz.const_add (ENNReal.ofReal ε)).limsup_eq
  rw [mul_zero, add_zero] at he
  apply le_trans _ he.le
  refine limsup_le_limsup ?_
  apply Eventually.of_forall
  intro i
  have h := lintegral_mono (μ := Pstd) (fun x =>
    dist_estimate (test a b l (s i) f x) (test a b l (t i) f x) hp)
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  exact h

theorem mean_cauchy {a : ℝ} (ha : 0 < a) (ha' : a < 2) (hf : Measurable f) (hf' : ∀ z, f z ≤ 1)
    {s t : ℕ → ℕ} (hs : Tendsto s atTop atTop) (ht : Tendsto t atTop atTop) :
    Tendsto (fun i => ∫⁻ x, edist (reading a (s i) f x) (reading a (t i) f x) ∂Pstd)
      atTop (𝓝 0) := by
  obtain ⟨b,hab,hb⟩ := choose_barrier ha ha'
  rw [← limsup_zero]
  apply le_antisymm _ (zero_le _)
  have hz := (loss_zero hab).add (loss_zero hab)
  rw [zero_add] at hz
  apply ge_of_tendsto hz
  filter_upwards [(pair_zero hb).eventually_ne (show (0 : ℝ≥0∞) ≠ ⊤ by simp)] with l hl
  have hh := retained_zero ha hab hl hf hf' hs ht
  have he := ((hh.const_add (lossTail a b l)).add_const (lossTail a b l)).limsup_eq
  rw [add_zero] at he
  apply le_trans _ he.le
  refine limsup_le_limsup ?_
  apply Eventually.of_forall
  intro i
  let U := reading a (s i) f
  let V := reading a (t i) f
  let u := retained a b l (s i) f
  let v := retained a b l (t i) f
  have h (x) : edist (U x) (V x) ≤ edist (U x) (u x) + edist (u x) (v x) + edist (V x) (v x) := by
    rw [edist_comm (V x) (v x)]
    exact (edist_triangle _ (v x) _).trans (add_le_add (edist_triangle _ (u x) _) le_rfl)
  have hU : Measurable U := (raw_meas a (s i) hf).ennreal_toReal
  have hV : Measurable V := (raw_meas a (t i) hf).ennreal_toReal
  have hu : Measurable u := (test_meas a b l (s i) hf).ennreal_toReal
  have hv : Measurable v := (test_meas a b l (t i) hf).ennreal_toReal
  apply le_trans (lintegral_mono (μ := Pstd) h)
  rw [lintegral_add_right _ (hV.edist hv),lintegral_add_left (hU.edist hu)]
  exact add_le_add (add_le_add (close_expected ha hab l (s i) hf hf') le_rfl)
    (close_expected ha hab l (t i) hf hf')

end Barrier

end Chart
end DiskDet.Sobolev

