import DiskDet.SemicircleRooting

/-! # Stability of the barrier under varying deterministic drifts -/
open MeasureTheory Filter Topology Set Real
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Semicircle
open HarmonicMass Sobolev Sobolev.Chart UniformEmbedding Barrier
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 110000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "H" => Lp ℝ 2 Pstd
local notation "Seq" => ℕ → ℝ
local notation "J" => Bool × ℕ
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open HarmonicKernel
open scoped ComplexConjugate
variable {a b x y : ℝ} {u v : ℕ → ℝ}

theorem stable_drift (hab : a < b) (l : ℕ) (z : Boundary) {d : ℕ → ℕ → ℝ} {e : ℕ → ℝ}
    (hd : ∀ k, Tendsto (fun n => d n k) atTop (𝓝 (e k)))
    (hbound : ∃ C, ∀ᶠ n in atTop, ∀ k, d n k ≤ a * scale k + C) :
    ∀ᵐ ω ∂Pstd, ∀ᶠ n in atTop,
      (∀ k ≥ l, X k ω z + d n k ≤ b * scale k) ↔
      (∀ k ≥ l, X k ω z + e k ≤ b * scale k) := by
  obtain ⟨C,hC⟩ := hbound
  have hpos : 0 < (b-a)/2 := by linarith
  have ht := (scale_top.const_mul_atTop hpos).eventually (eventually_ge_atTop C)
  filter_upwards [upper_eventually hpos z,ae_all_iff.mpr
    (fun k => X_neq z k (b * scale k - e k))] with ω hw hne
  by_cases hp : ∀ k ≥ l, X k ω z + e k ≤ b * scale k
  · obtain ⟨N,hN⟩ := eventually_atTop.1 (hw.and ht)
    have hf : ∀ᶠ n in atTop, ∀ k ∈ (↑(Finset.range N) : Set ℕ), l ≤ k →
        X k ω z + d n k ≤ b * scale k := by
      rw [eventually_all_finite (Finset.range N).finite_toSet]
      intro k _
      by_cases hk : l ≤ k
      · have hlt : X k ω z + e k < b * scale k := by
          exact lt_of_le_of_ne (hp k hk) (fun h => hne k (by linarith))
        filter_upwards [((hd k).const_add (X k ω z)).eventually (gt_mem_nhds hlt)] with n hn _
        exact le_of_lt hn
      · exact Eventually.of_forall fun _ h => (hk h).elim
    filter_upwards [hf,hC] with n hn hn'
    refine iff_of_true (fun k hk => ?_) hp
    rcases lt_or_ge k N with h|h
    · exact hn k (Finset.mem_range.mpr h) hk
    · obtain ⟨h₁,h₂⟩ := hN k h
      change C ≤ (b-a)/2 * scale k at h₂
      linarith only [h₁,h₂,hn' k]
  · have hbad := hp
    push_neg at hbad
    obtain ⟨k,hk,hk'⟩ := hbad
    filter_upwards [((hd k).const_add (X k ω z)).eventually (lt_mem_nhds hk')] with n hn
    exact iff_of_false (fun hv => not_le_of_gt hn (hv k hk)) hp

theorem fixed_mixed (hu : Tendsto u atTop (𝓝[>] 0)) (x y : ℝ) (k : ℕ) :
    Tendsto (fun n => mixed x (u n) y (R k)) atTop
      (𝓝 (K (V k (edge y)) (edge x))) := by
  have he : K (V k (edge y)) (edge x) = cross x y (R k) := by
    rw [V,radialPoint_eq (Rpos _) (Rlt _),cross,K,K]
    have hc := Complex.norm_conj (1 - chart x * conj ((R k:ℂ)*chart y))
    rw [map_sub,map_one,map_mul,starRingEnd_self_apply] at hc
    change -2 * log ‖(1:ℂ) - R k * chart y * conj (chart x)‖ = _
    rw [mul_comm (conj (chart x))] at hc
    rw [hc]
  rw [he]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht := cross_cont y (z := x) (by simp) (cross_ne (by simp) y (Rpos k).le (Rlt k))
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp ht (ε/2) (by positivity)
  filter_upwards [hu.eventually self_mem_nhdsWithin,
    (tendsto_nhdsWithin_iff.mp hu).1.eventually (gt_mem_nhds hδ)] with n hn hs
  have hi := good_cross x y (show 0 < u n from hn) (Rpos k).le (Rlt k)
  have hθ (θ : ℝ) : |cross (circleMap x (u n) θ) y (R k) - cross x y (R k)| ≤ ε/2 := by
    have hb : dist (circleMap x (u n) θ,R k) ((x:ℂ),R k) < δ := by
      rw [Prod.dist_eq,dist_eq_norm,radius x θ hn,dist_self,max_lt_iff]
      exact ⟨hs,hδ⟩
    have h := hd hb
    simp only [Real.dist_eq] at h
    exact h.le
  have hl := avg_mono (good_const x (u n) (cross x y (R k) - ε/2)) hi
    (fun θ _ => by linarith only [(abs_le.mp (hθ θ)).1])
  have hr := avg_mono hi (good_const x (u n) (cross x y (R k) + ε/2))
    (fun θ _ => by linarith only [(abs_le.mp (hθ θ)).2])
  rw [avg_const] at hl hr
  rw [Real.dist_eq,abs_lt,mixed]
  constructor <;> linarith

end DiskDet.Semicircle
end
