import DiskDet.RealTruncation

/-! # The mixed correlation limit is independent of the approaching radii -/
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

open scoped Classical
theorem shift_limit (a : ℝ) (x : ℕ → ℝ) (z y u : Boundary) (k : ℕ)
    {s t : ℕ → Radius} (hs : nearOne s) (ht : nearOne t) :
    Tendsto (fun i => shifted a (pt (s i) z) (pt (t i) y) x u k) atTop
      (𝓝 (shifted a z.val y.val x u k)) :=
  (tendsto_const_nhds.add ((kernel_interior hs (V k u) z).const_mul _)).add
    ((kernel_interior ht (V k u) y).const_mul _)

theorem eventual_upper {a b : ℝ} (ha : 0 < a) (hab : a < b) {z y : Boundary} (h : z ≠ y) :
    ∀ᵐ x ∂Pstd, ∀ᶠ k in atTop, ∀ n m : Radius,
      shifted a (pt n z) (pt m y) x z k ≤ b * scale k := by
  have hp : 0 < (b-a)/2 := by linarith
  have ht := scale_top.const_mul_atTop hp
  filter_upwards [upper_eventually hp z] with x hx
  filter_upwards [hx,Filter.tendsto_atTop.mp ht (a * Real.log 2 + a/2 * kernelBound z y)]
    with k hk hd n m
  have hs : K (V k z) (pt n z) ≤ 2 * scale k + 2 * Real.log 2 := by
    rw [kernel_sym]
    exact k_scale n k z z
  have hh : K (V k z) (pt m y) ≤ kernelBound z y := k_distance h (tick k) m
  unfold shifted
  linarith only [hd,hk,mul_le_mul_of_nonneg_left hs ha.le,
    mul_le_mul_of_nonneg_left hh ha.le]

theorem pass_stable {a b : ℝ} (ha : 0 < a) (hab : a < b) (l : ℕ)
    {z y : Boundary} (h : z ≠ y) {s t : ℕ → Radius} (hs : nearOne s)
    (ht : nearOne t) :
    ∀ᵐ x ∂Pstd, ∀ᶠ i in atTop,
      pass a b l (pt (s i) z) (pt (t i) y) x z ↔ pass a b l z.val y.val x z := by
  have hn : ∀ᵐ x ∂Pstd, ∀ k, shifted a z.val y.val x z k ≠ b * scale k := by
    refine ae_all_iff.mpr fun k => ?_
    filter_upwards [X_neq z k (b * scale k - a/2*K (V k z) z.val - a/2*K (V k z) y.val)]
      with x hx he
    apply hx
    unfold shifted at he
    linarith
  filter_upwards [eventual_upper ha hab h,hn] with x hx hne
  by_cases hp : pass a b l z.val y.val x z
  · obtain ⟨N,hN⟩ := eventually_atTop.1 hx
    have hf : ∀ᶠ i in atTop, ∀ k ∈ (↑(Finset.range N) : Set ℕ), l ≤ k →
        shifted a (pt (s i) z) (pt (t i) y) x z k ≤ b * scale k := by
      rw [eventually_all_finite (Finset.range N).finite_toSet]
      intro k _
      by_cases hk : l ≤ k
      · have hd := lt_of_le_of_ne (hp k hk) (hne k)
        filter_upwards [(shift_limit a x z y z k hs ht).eventually (gt_mem_nhds hd)] with i hi _
        exact le_of_lt hi
      · exact Eventually.of_forall fun _ h' => (hk h').elim
    filter_upwards [hf] with i hi
    refine iff_of_true (fun k hk => ?_) hp
    rcases lt_or_ge k N with hlt|hge
    · exact hi k (Finset.mem_range.mpr hlt) hk
    · exact hN k hge _ _
  · have hbad := hp
    unfold pass at hbad
    push_neg at hbad
    obtain ⟨k,hk,hk'⟩ := hbad
    filter_upwards [(shift_limit a x z y z k hs ht).eventually (lt_mem_nhds hk')] with i hi
    exact iff_of_false (fun hv => not_le_of_gt hi (hv k hk)) hp


theorem mixed_formula (a b : ℝ) (l : ℕ) (n m : Radius) (z y : Boundary) :
    (∫⁻ x, G a b l n x z * G a b l m x y ∂Pstd) =
      ENNReal.ofReal (Real.exp ((a/2)^2 * K (pt n z) (pt m y))) *
        ∫⁻ x, passed a b l z y (pt n z) (pt m y) x ∂Pstd := by
  have h := two_insert (rays z y) (pt n z) (pt m y) (a/2) (check_meas b l)
  have h1 (x) : insertion (pt n z) (a/2) x * (insertion (pt m y) (a/2) x *
      checkBoth b l (readAt (rays z y) x)) = G a b l n x z * G a b l m x y := by
    have he : accepted b l (readAt (rays z y) x) ↔ keep b l x z ∧ keep b l x y := by rfl
    rw [weight_insert,weight_insert,checkBoth,if_congr he rfl rfl]
    by_cases hz : keep b l x z <;> by_cases hy : keep b l x y <;> simp [G,hz,hy]
  have h2 (x) : checkBoth b l (readAt (rays z y) x +
      drift (rays z y) (pt m y) (a/2) + drift (rays z y) (pt n z) (a/2)) =
      passed a b l z y (pt n z) (pt m y) x := by
    unfold passed
    simp only [pass_swap a b l (pt n z).val (pt m y).val]
    unfold checkBoth
    apply if_congr _ rfl rfl
    exact Iff.rfl
  simp_rw [h1,h2] at h
  exact h


theorem passed_limit {a b : ℝ} (ha : 0 < a) (hab : a < b) (l : ℕ)
    {z y : Boundary} (h : z ≠ y) {s t : ℕ → Radius} (hs : nearOne s)
    (ht : nearOne t) :
    Tendsto (fun i => ∫⁻ x, passed a b l z y (pt (s i) z) (pt (t i) y) x ∂Pstd)
      atTop (𝓝 (∫⁻ x, passed a b l z y z.val y.val x ∂Pstd)) := by
  refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
    (fun i => passed_meas a b l z y _ _) ?_ (by simp) ?_
  · intro i
    apply ae_of_all
    intro x
    unfold passed
    split <;> simp
  filter_upwards [pass_stable ha hab l h hs ht,pass_stable ha hab l h.symm ht hs] with x hz hy
  apply tendsto_const_nhds.congr'
  filter_upwards [hz,hy] with i hiz hiy
  have he := (pass_swap a b l (pt (s i) z) (pt (t i) y) x y).trans
    (hiy.trans (pass_swap a b l y.val z.val x y))
  unfold passed
  exact if_congr (and_congr hiz he).symm rfl rfl

theorem correlation_limit {a b : ℝ} (ha : 0 < a) (hab : a < b) (l : ℕ)
    {z y : Boundary} (h : z ≠ y) {s t : ℕ → Radius} (hs : nearOne s)
    (ht : nearOne t) :
    Tendsto (fun i => ∫⁻ x, G a b l (s i) x z * G a b l (t i) x y ∂Pstd)
      atTop (𝓝 (correlation a b l z y)) := by
  simp_rw [mixed_formula]
  have he := ENNReal.tendsto_ofReal (((kernel_limit hs ht h).const_mul ((a/2)^2)).rexp)
  exact ENNReal.Tendsto.mul he (Or.inl (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
    (passed_limit ha hab l h hs ht) (Or.inr ENNReal.ofReal_ne_top)



end Arbitrary

end Barrier

end Chart
end DiskDet.Sobolev

