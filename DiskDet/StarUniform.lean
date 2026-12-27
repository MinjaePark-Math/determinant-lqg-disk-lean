import DiskDet.StarIntegral

/-! # A uniform bound for the integer moments of the inserted approximations -/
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

def bound (a : ℝ) (m : ℕ) := E (constant a m) * ∑ _i : Option (Fin m), cap (degree a m) ^ m

theorem degree_pos {a : ℝ} (ha : 0 < a) (m : ℕ) : 0 < degree a m := by
  unfold degree
  positivity

theorem bound_finite {a : ℝ} (ha : 0 < a) {m : ℕ} (h : degree a m < 1) :
    bound a m ≠ ⊤ := by
  apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
  apply ne_of_lt
  apply ENNReal.sum_lt_top.mpr
  exact fun _ _ => lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top (cap_finite (degree_pos ha m) h))

theorem energy_integral {a : ℝ} (ha : 0 < a) (m k n : ℕ) :
    (∫⁻ z, E (energy a k n z) ∂arcs m) ≤ bound a m := by
  apply (lintegral_mono (μ := arcs m) (max_star a k n)).trans
  have hm (i : Option (Fin m)) (_ : i ∈ Finset.univ) :
      Measurable (fun z => E (degree a m * star k n z i)) :=
    E_cont.measurable.comp (measurable_const.mul (star_cont k n i).measurable)
  rw [lintegral_const_mul' _ _ (show E (constant a m) ≠ ⊤ from ENNReal.ofReal_ne_top),
    lintegral_finset_sum _ hm]
  exact mul_le_mul_left' (Finset.sum_le_sum fun i _ => star_integral (degree_pos ha m) k n i) _

theorem cont_Y (a : ℝ) (k n : ℕ) (x : ℕ → ℝ) : Continuous (Y a k n x) :=
  ((continuous_const.mul (continuous_fourier (Rpos n) (Rlt n) x)).sub continuous_const).add
    (continuous_const.mul (cont_slice k root))

theorem Y_meas (a : ℝ) (k n : ℕ) : Measurable (Function.uncurry (Y a k n)) :=
  ((measurable_const.mul (Xmeas n)).sub measurable_const).add
    (measurable_const.mul ((cont_slice k root).measurable.comp measurable_snd))

def mass (a : ℝ) (k n : ℕ) (x : ℕ → ℝ) := ∫⁻ z, E (Y a k n x z) ∂arcLaw

theorem mass_meas (a : ℝ) (k n : ℕ) : Measurable (mass a k n) := by
  apply Measurable.lintegral_prod_right
  exact E_cont.measurable.comp (Y_meas a k n)

theorem product_meas (m : ℕ) (f : (ℕ → ℝ) → Boundary → ℝ)
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : (ℕ → ℝ) × (Fin m → Boundary) => E (∑ i, f p.1 (p.2 i))) := by
  have hg (i : Fin m) : Measurable (fun p : (ℕ → ℝ) × (Fin m → Boundary) => (p.1,p.2 i)) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  have hY (i : Fin m) := hf.comp (hg i)
  have he := Finset.measurable_sum Finset.univ (fun i _ => hY i)
  have hm := E_cont.measurable.comp he
  simpa only [Function.comp_def,Function.uncurry] using hm

set_option maxHeartbeats 2100000 in
theorem swap_product (m : ℕ) (f : (ℕ → ℝ) → Boundary → ℝ)
    (hf : Measurable (Function.uncurry f)) (hc : ∀ x, Continuous (f x)) :
    (∫⁻ x, (∫⁻ y, E (f x y) ∂arcLaw)^m ∂Pstd) =
      ∫⁻ z, ∫⁻ x, E (∑ i, f x (z i)) ∂Pstd ∂arcs m := by
  have h (x : ℕ → ℝ) : (∫⁻ y, E (f x y) ∂arcLaw)^m =
      ∫⁻ z, E (∑ i, f x (z i)) ∂arcs m := (exp_product m (hc x)).symm
  apply Eq.trans (lintegral_congr (μ := Pstd) h)
  exact lintegral_lintegral_swap (μ := Pstd) (ν := arcs m)
    (f := fun x z => E (∑ i, f x (z i))) (product_meas m f hf).aemeasurable

theorem uniform {a : ℝ} (ha : 0 < a) (m k n : ℕ) :
    (∫⁻ x, mass a k n x ^ m ∂Pstd) ≤ bound a m := by
  unfold mass
  rw [swap_product m _ (Y_meas a k n) (cont_Y a k n)]
  simp_rw [gaussian_moment]
  exact energy_integral ha m k n

end Star

end Barrier

end Chart
end DiskDet.Sobolev

