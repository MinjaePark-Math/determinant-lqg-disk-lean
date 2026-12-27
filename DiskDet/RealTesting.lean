import DiskDet.RealCorrelation

/-! # Uniform domination for the off-grid mixed moments -/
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

namespace Arbitrary

theorem mixed_majorant {a : ℝ} (ha : 0 < a) (b : ℝ) {l : ℕ} {n m : Radius}
    (hn : width n ≤ delta l) (hm : width m ≤ delta l) (z y : Boundary) :
    (∫⁻ x, G a b l n x z * G a b l m x y ∂Pstd) ≤ majorant a b l z y := by
  by_cases hd : ‖z.val-y.val‖ ≤ delta l
  · apply le_add_right
    obtain ⟨k,hlk,hkn,hkm,hb,hs⟩ := find_shell hn hm hd
    apply le_trans _ (ENNReal.le_tsum (f := fun j => shell a b (j+l) z y) (k-l))
    have hy : y ∈ arc z (delta k) := by
      change ‖y.val-z.val‖ ≤ _
      rw [norm_sub_rev]
      exact hb
    rw [Nat.sub_add_cancel hlk,shell,indicator_of_mem hy]
    exact mixed_bound ha hlk hkn hkm hb hs
  unfold majorant
  apply le_add_left
  have hk : K (pt n z) (pt m y) ≤ 2 * scale l + 2 * Real.log 2 := by
    apply k_upper
    change delta l ≤ _
    linarith [(abs_le.mp (sep_triangle n m z y)).1,sep_scale n m z y]
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (weightAt a n x z * weightAt a m x y) ∂Pstd := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [ENNReal.ofReal_mul (show 0 ≤ weightAt a n x z from (Real.exp_pos _).le)]
      exact mul_le_mul' (G_le _ _ _ _ _ _) (G_le _ _ _ _ _ _)
    _ = ENNReal.ofReal (Real.exp (a^2/4 * K (pt n z) (pt m y))) :=
      cross_density a n.property.1 n.property.2 m.property.1 m.property.2 z y
    _ ≤ farBound a l :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hk (by positivity)))


variable {f : Boundary → ℝ≥0∞}

def moment (a b : ℝ) (l : ℕ) (n m : Radius) (z y : Boundary) :=
  ∫⁻ x, G a b l n x z * G a b l m x y ∂Pstd

theorem moment_meas (a b : ℝ) (l : ℕ) (n m : Radius) :
    Measurable (Function.uncurry (moment a b l n m)) := by
  have h (i : Radius) (π : Boundary × Boundary → Boundary) (hπ : Measurable π) :
      Measurable (fun p : (Boundary × Boundary) × (ℕ → ℝ) => G a b l i p.2 (π p.1)) := by
    change Measurable (Function.uncurry (G a b l i) ∘
      (fun p : (Boundary × Boundary) × (ℕ → ℝ) => (p.2,π p.1)))
    exact (Gmeas _ _ _ _).comp (measurable_snd.prodMk (hπ.comp measurable_fst))
  exact ((h n Prod.fst measurable_fst).mul (h m Prod.snd measurable_snd)).lintegral_prod_right

def momentTest (a b : ℝ) (l : ℕ) (n m : Radius) (f : Boundary → ℝ≥0∞) (z y : Boundary) :=
  moment a b l n m z y * (f z * f y)

theorem momentTest_meas (a b : ℝ) (l : ℕ) (n m : Radius) (hf : Measurable f) :
    Measurable (Function.uncurry (momentTest a b l n m f)) :=
  (moment_meas a b l n m).mul ((hf.comp measurable_fst).mul (hf.comp measurable_snd))

theorem test_le {a : ℝ} (ha : 0 < a) (b : ℝ) {l : ℕ} {n m : Radius} (hn : width n ≤ delta l) (hm : width m ≤ delta l)
    (hf' : ∀ z, f z ≤ 1) (z y : Boundary) :
    momentTest a b l n m f z y ≤ majorant a b l z y := by
  unfold momentTest
  have h1 : f z * f y ≤ 1 := mul_le_one' (hf' z) (hf' y)
  exact (mul_le_of_le_one_right' h1).trans (mixed_majorant ha b hn hm z y)

theorem test_limit {a b : ℝ} (ha : 0 < a) (hab : a < b) {l : ℕ}
    (hl : pairTail a b l ≠ ⊤) (hf : Measurable f) (hf' : ∀ z, f z ≤ 1)
    {s t : ℕ → Radius} (hs : nearOne s) (ht : nearOne t)
    (hs' : ∀ i, width (s i) ≤ delta l) (ht' : ∀ i, width (t i) ≤ delta l) :
    Tendsto (fun i => ∫⁻ z, ∫⁻ y, momentTest a b l (s i) (t i) f z y ∂arcLaw ∂arcLaw)
      atTop (𝓝 (∫⁻ z, ∫⁻ y, limitTest a b l f z y ∂arcLaw ∂arcLaw)) := by
  have hfin : pairTail a b l + farBound a l ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hl,ENNReal.ofReal_ne_top⟩
  refine tendsto_lintegral_of_dominated_convergence (fun _ => pairTail a b l + farBound a l)
    (fun i => (momentTest_meas a b l (s i) (t i) hf).lintegral_prod_right)
    (fun i => ae_of_all _ fun z => (lintegral_mono
      (test_le ha b (hs' i) (ht' i) hf' z)).trans (majorant_mean a b l z)) (by simpa using hfin) ?_
  apply ae_of_all
  intro z
  have hm (i) : Measurable (momentTest a b l (s i) (t i) f z) := by
    change Measurable (Function.uncurry (momentTest a b l (s i) (t i) f) ∘ fun y => (z,y))
    exact (momentTest_meas _ _ _ _ _ hf).comp (measurable_const.prodMk measurable_id)
  refine tendsto_lintegral_of_dominated_convergence (majorant a b l z) hm
    (fun i => ae_of_all _ (test_le ha b (hs' i) (ht' i) hf' z))
    (ne_of_lt ((majorant_mean a b l z).trans_lt (lt_top_iff_ne_top.mpr hfin))) ?_
  filter_upwards [diffuse z] with y hy
  have h1 : f z * f y ≤ 1 := mul_le_one' (hf' z) (hf' y)
  exact ENNReal.Tendsto.mul_const (correlation_limit ha hab l hy hs ht)
    (Or.inr (ne_of_lt (h1.trans_lt ENNReal.one_lt_top)))



end Arbitrary

end Barrier

end Chart
end DiskDet.Sobolev

