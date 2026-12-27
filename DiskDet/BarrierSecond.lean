import DiskDet.BarrierObstruction

/-! # Uniform second moment of the retained angular mass -/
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

def farBound (a : ℝ) (l : ℕ) :=
  ENNReal.ofReal (Real.exp (a^2/4 * (2 * scale l + 2 * Real.log 2)))

theorem point_second {a : ℝ} (b : ℝ) (l n : ℕ) (z y : Boundary) :
    (∫⁻ x, G a b l n x z * G a b l n x y ∂Pstd) ≤
      (∫⁻ x, pairs a b l n x z y ∂Pstd) + farBound a l := by
  by_cases h : ‖z.val-y.val‖ ≤ delta l
  · simp only [pairs,if_pos h]
    exact le_self_add
  apply le_add_left
  have hk : K (V n z) (V n y) ≤ 2 * scale l + 2 * Real.log 2 := by
    apply k_upper
    change delta l ≤ _
    linarith [(abs_le.mp (sep_triangle n n z y)).1,sep_scale n n z y]
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (W a n x z * W a n x y) ∂Pstd := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [ENNReal.ofReal_mul (Wpos a n x z).le]
      exact mul_le_mul' (G_le _ _ _ _ _ _) (G_le _ _ _ _ _ _)
    _ = ENNReal.ofReal (Real.exp (a^2/4 * K (V n z) (V n y))) :=
      cross_density a (Rpos _) (Rlt _) (Rpos _) (Rlt _) z y
    _ ≤ farBound a l :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hk (by positivity)))

theorem total_second {a : ℝ} (ha : 0 < a) (b : ℝ) {l n : ℕ} (hl : l ≤ n) :
    (∫⁻ x, total a b l n x * total a b l n x ∂Pstd) ≤ pairTail a b l + farBound a l := by
  have hg := Gmeas a b l n
  have hm (x : ℕ → ℝ) : Measurable (G a b l n x) := by
    change Measurable (Function.uncurry (G a b l n) ∘ (fun z => (x,z)))
    exact hg.comp (measurable_const.prodMk measurable_id)
  have he (x) : total a b l n x * total a b l n x =
      ∫⁻ z, ∫⁻ y, G a b l n x z * G a b l n x y ∂arcLaw ∂arcLaw := by
    simp_rw [lintegral_const_mul _ (hm x),lintegral_mul_const _ (hm x)]
    rfl
  have h3 : Measurable (fun p : ((ℕ → ℝ) × Boundary) × Boundary =>
      G a b l n p.1.1 p.1.2 * G a b l n p.1.1 p.2) := by
    have hY : Measurable (fun p : ((ℕ → ℝ) × Boundary) × Boundary => G a b l n p.1.1 p.2) := by
      change Measurable (Function.uncurry (G a b l n) ∘
        fun p : ((ℕ → ℝ) × Boundary) × Boundary => (p.1.1,p.2))
      exact hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    exact (hg.comp measurable_fst).mul hY
  simp_rw [he]
  rw [lintegral_lintegral_swap (h3.lintegral_prod_right (ν := arcLaw)).aemeasurable]
  calc
    _ ≤ ∫⁻ _z, pairTail a b l + farBound a l ∂arcLaw := by
      apply lintegral_mono
      intro z
      dsimp only
      have h : Measurable (fun p : (ℕ → ℝ) × Boundary =>
          G a b l n p.1 z * G a b l n p.1 p.2) :=
        ((slice hg z).comp measurable_fst).mul hg
      rw [lintegral_lintegral_swap (f := fun x y => G a b l n x z * G a b l n x y)
        h.aemeasurable]
      apply le_trans (lintegral_mono (μ := arcLaw) (point_second (a := a) b l n z))
      rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
      refine add_le_add ?_ le_rfl
      apply le_trans (lintegral_mono (μ := arcLaw) (pair_majorant ha b hl z))
      rw [lintegral_tsum (fun j => (shell_meas a b (j+l) z).aemeasurable)]
      exact ENNReal.tsum_le_tsum fun j => shell_bound a b (j+l) z
    _ = _ := by simp

end Barrier

end Chart
end DiskDet.Sobolev

