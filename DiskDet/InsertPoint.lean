import DiskDet.InsertBudget

/-! # Almost sure integrability of a singular weight at a prescribed point -/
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

open Thick Frostman
open scoped Classical

def singular (p : ℝ) (y z : Boundary) := ENNReal.ofReal (dist z y ^ (-p))

def part (p : ℝ) (y : Boundary) (ok : ℕ → Prop) (k : ℕ) : Boundary → ℝ≥0∞ :=
  if ok k then (cell k y).indicator (fun _ => price p k) else 0

theorem part_meas (p : ℝ) (y : Boundary) (ok : ℕ → Prop) (k : ℕ) :
    Measurable (part p y ok k) := by
  unfold part
  split
  · exact measurable_const.indicator measurableSet_ball
  · exact measurable_const

theorem singular_bound {p : ℝ} (hp : 0 < p) (y z : Boundary)
    (ok : ℕ → Prop) {l : ℕ} (h : ∀ k ≥ l, ok k) :
    singular p y z ≤ ENNReal.ofReal ((delta l/4)^(-p)) +
      ENNReal.ofReal ((4 * Real.exp 1)^p) * ∑' k, part p y ok k z := by
  by_cases he : dist z y = 0
  · simp [singular,he,Real.zero_rpow (neg_ne_zero.mpr hp.ne')]
  have hd := lt_of_le_of_ne dist_nonneg (Ne.symm he)
  by_cases hl : dist z y ≤ delta l/4
  · obtain ⟨k,hk,hu,hv⟩ := scale_choice hd hl
    apply le_add_left
    apply le_trans _ (mul_le_mul_left' (ENNReal.le_tsum (f := fun i => part p y ok i z) k) _)
    rw [part,if_pos (h k hk),indicator_of_mem (show z ∈ cell k y from hu),price,
      ← ENNReal.ofReal_mul (by positivity),singular]
    apply ENNReal.ofReal_le_ofReal
    have h1 : Real.exp (p * scale k) = delta k ^ (-p) := by
      rw [delta,← Real.exp_mul]
      congr 1
      ring
    rw [h1]
    have h2 := Real.rpow_le_rpow_of_nonpos (delta_pos k) hv (neg_nonpos.mpr hp.le)
    rw [Real.mul_rpow (by positivity) hd.le, Real.rpow_neg (by positivity : 0 ≤ 4 * Real.exp 1)] at h2
    exact (inv_mul_le_iff₀ (by positivity : 0 < (4 * Real.exp 1)^p)).mp h2
  · apply le_add_right
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
      (by have := delta_pos l; positivity) (le_of_not_ge hl) (neg_nonpos.mpr hp.le))

theorem single_mark {a : ℝ} (ha : 0 < a) (ha' : a < 2)
    {C : (ℕ → ℝ) → FiniteMeasure Boundary} {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (hm : Measurable (fun x => (C x : Measure Boundary)))
    (hl : ∀ᵐ x ∂Pstd, Tendsto (fun i => approx a (s i) x) atTop (𝓝 (C x)))
    (y : Boundary) :
    ∀ᵐ x ∂Pstd, (∫⁻ z, singular (a^2/2) y z ∂(C x : Measure Boundary)) ≠ ⊤ := by
  obtain ⟨b,hb,hab,hp⟩ := choose_slope ha ha'
  filter_upwards [low_eventually hb y,finite_low ha hab hp hs hm hl y] with x hx hfin
  let ok := fun k => x ∉ high b k y
  obtain ⟨l,hl'⟩ := eventually_atTop.mp hx
  have he (k) : (∫⁻ z, part (a^2/2) y ok k z ∂(C x : Measure Boundary)) =
      price (a^2/2) k * missing C b k y x := by
    by_cases hk : ok k
    · rw [part,if_pos hk,lintegral_indicator (show MeasurableSet (cell k y) from measurableSet_ball),setLIntegral_const,
        missing,indicator_of_mem (show x ∈ (high b k y)ᶜ from hk)]
    · rw [part,if_neg hk,missing,indicator_of_notMem (show x ∉ (high b k y)ᶜ from hk)]
      simp
  apply ne_top_of_le_ne_top _ (lintegral_mono (μ := (C x : Measure Boundary)) fun z =>
    singular_bound (by positivity : 0 < a^2/2) y z ok (l := l) hl')
  have ht := Measurable.ennreal_tsum (part_meas (a^2/2) y ok)
  rw [lintegral_add_left measurable_const,lintegral_const,lintegral_const_mul _ ht,
    lintegral_tsum (fun k => (part_meas _ _ _ k).aemeasurable)]
  simp_rw [he]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin⟩

end Insert

end Barrier

end Chart
end DiskDet.Sobolev

