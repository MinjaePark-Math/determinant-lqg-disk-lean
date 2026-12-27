import DiskDet.SemicircleDrift

/-! # Limit of the probability of passing both barriers -/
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

open scoped Classical
open HarmonicKernel
open scoped ComplexConjugate
variable {a b x y : ℝ} {u v : ℕ → ℝ}

theorem one_ray_limit (ha : 0 < a) (hab : a < b) (l : ℕ) (hxy : x ≠ y)
    (hu : Tendsto u atTop (𝓝[>] 0)) (hv : Tendsto v atTop (𝓝[>] 0)) :
    ∀ᵐ ω ∂Pstd, ∀ᶠ n in atTop,
      (∀ k ≥ l, X k ω (edge x) + a/2 *
        (mixed x (u n) x (R k) + mixed y (v n) x (R k)) ≤ b * scale k) ↔
        pass a b l (edge x) (edge y) ω (edge x) := by
  let d := fun n k => a/2 * (mixed x (u n) x (R k) + mixed y (v n) x (R k))
  let e := fun k => a/2 * (K (V k (edge x)) (edge x) + K (V k (edge x)) (edge y))
  have hd (k) : Tendsto (fun n => d n k) atTop (𝓝 (e k)) :=
    ((fixed_mixed hu x x k).add (fixed_mixed hv y x k)).const_mul _
  have he : ∃ C, ∀ᶠ n in atTop, ∀ k, d n k ≤ a * scale k + C := by
    refine ⟨a/2 * (traceK y x + 2 + 4*log 2),?_⟩
    filter_upwards [small hu,small hv] with n hn hn' k
    have hx := mixed_scale x x hn.1 k
    have hy := mixed_upper hn'.1 (Rpos k).le (Rlt k) hxy.symm
    have h : mixed x (u n) x (R k) + mixed y (v n) x (R k) ≤
        2 * scale k + (traceK y x + 2 + 4*log 2) := by linarith only [hx,hy,hn'.2]
    unfold d
    linarith only [mul_le_mul_of_nonneg_left h ha.le]
  have h := stable_drift hab l (edge x) hd he
  simpa only [d,e,pass,Barrier.shifted,mul_add,add_assoc] using h

theorem two_ray_limit (ha : 0 < a) (hab : a < b) (l : ℕ) (hxy : x ≠ y)
    (hu : Tendsto u atTop (𝓝[>] 0)) (hv : Tendsto v atTop (𝓝[>] 0)) :
    ∀ᵐ ω ∂Pstd, ∀ᶠ n in atTop,
      checkBoth b l (raySamples x y ω + rayDrift a x y (u n) (v n)) =
        passed a b l (edge x) (edge y) (edge x) (edge y) ω := by
  filter_upwards [one_ray_limit ha hab l hxy hu hv,one_ray_limit ha hab l hxy.symm hv hu]
    with ω hx hy
  filter_upwards [hx,hy] with n h₁ h₂
  have h₃ := h₂.trans (pass_swap a b l (edge y) (edge x) ω (edge y))
  simp only [add_comm (mixed y (v n) y _) (mixed x (u n) y _)] at h₃
  unfold checkBoth passed
  exact if_congr (and_congr h₁ h₃) rfl rfl

theorem passMass_limit (ha : 0 < a) (hab : a < b) (l : ℕ) (hxy : x ≠ y)
    (hu : Tendsto u atTop (𝓝[>] 0)) (hv : Tendsto v atTop (𝓝[>] 0)) :
    Tendsto (fun n => passMass a b x y (u n) (v n) l) atTop
      (𝓝 (∫⁻ ω, passed a b l (edge x) (edge y) (edge x) (edge y) ω ∂Pstd)) := by
  unfold passMass
  refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
    (fun n => (check_meas b l).comp ((raySamples_meas x y).add measurable_const))
    ?_ (by simp) ?_
  · intro n
    apply ae_of_all
    intro ω
    unfold checkBoth
    dsimp only
    split <;> simp
  filter_upwards [two_ray_limit ha hab l hxy hu hv] with ω hω
  exact tendsto_const_nhds.congr' (EventuallyEq.symm hω)

theorem retainedKernel_limit (B : SmoothBasis) (ha : 0 < a) (hab : a < b) (l : ℕ)
    (hxy : x ≠ y) (hu : Tendsto u atTop (𝓝[>] 0)) (hv : Tendsto v atTop (𝓝[>] 0))
    (hp : ∀ n, 0 < u n) (hq : ∀ n, 0 < v n)
    (hd : Tendsto (fun n => dirPair (hp n) (hq n) (x,y)) atTop (𝓝 0)) :
    Tendsto (fun n => retainedKernel B a b (u n) (v n) l (x,y)) atTop
      (𝓝 (correlation a b l (edge x) (edge y))) := by
  have hk : Tendsto (fun n => fullPair (hp n) (hq n) (x,y)) atTop (𝓝 (traceK x y)) := by
    simpa only [zero_add] using hd.add (harmonic_limit hu hv hxy)
  have hf := ENNReal.tendsto_ofReal ((hk.const_mul (a^2/4)).rexp)
  have h := ENNReal.Tendsto.mul hf (Or.inl (ENNReal.ofReal_pos.mpr (exp_pos _)).ne')
    (passMass_limit ha hab l hxy hu hv) (Or.inr ENNReal.ofReal_ne_top)
  unfold correlation
  rw [show (a/2)^2 = a^2/4 by ring]
  exact h.congr' (Eventually.of_forall fun n => (retained_formula B a b x y (hp n) (hq n) l).symm)

end DiskDet.Semicircle
end
