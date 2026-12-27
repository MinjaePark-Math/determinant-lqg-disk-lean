import DiskDet.SemicircleCrossShift

/-! # Convergence of the mixed semicircle and radial correlation off the diagonal -/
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

open scoped Classical
variable {m : ℕ → ℕ}

theorem edge_distinct (hxy : x ≠ y) : edge x ≠ edge y := by
  intro h
  have he : chart x = chart y := congrArg Subtype.val h
  have ht := congrArg CayleyKernel.f he
  rw [inverse_chart (by simp),inverse_chart (by simp)] at ht
  exact hxy (Complex.ofReal_injective ht)

theorem crossDrift_limit (a x y : ℝ) (j : Bool) (k : ℕ)
    (hu : Tendsto u atTop (𝓝[>] 0)) (hm : Tendsto m atTop atTop) :
    Tendsto (fun i => crossDrift a x y (u i) (m i) (j,k)) atTop
      (𝓝 (a/2 * (K (V k (edge (along x y j))) (edge x) +
        K (V k (edge (along x y j))) (edge y)))) :=
  ((fixed_mixed hu x (along x y j) k).add
    ((k_interior (V k (edge (along x y j))) (edge y)).comp hm)).const_mul _

theorem crossDrift_bound (ha : 0 < a) (hxy : x ≠ y) (j : Bool)
    (hu : Tendsto u atTop (𝓝[>] 0)) (m : ℕ → ℕ) :
    ∃ C, ∀ᶠ i in atTop, ∀ k, crossDrift a x y (u i) (m i) (j,k) ≤ a * scale k + C := by
  cases j
  · refine ⟨a/2 * (traceK x y + 2 + 4*log 2),?_⟩
    filter_upwards [small hu] with i hi k
    have hx := mixed_upper hi.1 (Rpos k).le (Rlt k) hxy
    have hy := k_scale (m i) k (edge y) (edge y)
    rw [kernel_sym] at hy
    change a/2 * (mixed x (u i) y (R k) + K (V k (edge y)) (V (m i) (edge y))) ≤ _
    linarith only [mul_le_mul_of_nonneg_left hx ha.le,mul_le_mul_of_nonneg_left hy ha.le,
      mul_le_mul_of_nonneg_left hi.2 ha.le]
  · refine ⟨a/2 * (2*log 2 + kernelBound (edge x) (edge y)),?_⟩
    filter_upwards [small hu] with i hi k
    have hx := mixed_scale x x hi.1 k
    have hy := k_distance (edge_distinct hxy) k (m i)
    change a/2 * (mixed x (u i) x (R k) + K (V k (edge x)) (V (m i) (edge y))) ≤ _
    linarith only [mul_le_mul_of_nonneg_left hx ha.le,mul_le_mul_of_nonneg_left hy ha.le]

theorem cross_one_ray (ha : 0 < a) (hab : a < b) (l : ℕ) (hxy : x ≠ y) (j : Bool)
    (hu : Tendsto u atTop (𝓝[>] 0)) (hm : Tendsto m atTop atTop) :
    ∀ᵐ ω ∂Pstd, ∀ᶠ i in atTop,
      (∀ k ≥ l, raySamples x y ω (j,k) + crossDrift a x y (u i) (m i) (j,k) ≤ b * scale k) ↔
        pass a b l (edge x) (edge y) ω (edge (along x y j)) := by
  have h := stable_drift hab l (edge (along x y j))
    (d := fun i k => crossDrift a x y (u i) (m i) (j,k))
    (fun k => crossDrift_limit a x y j k hu hm) (crossDrift_bound ha hxy j hu m)
  simpa only [raySamples,pass,Barrier.shifted,mul_add,add_assoc] using h

theorem crossPass_limit (ha : 0 < a) (hab : a < b) (l : ℕ) (hxy : x ≠ y)
    (hu : Tendsto u atTop (𝓝[>] 0)) (hm : Tendsto m atTop atTop) :
    Tendsto (fun i => crossPass a b x y (u i) l (m i)) atTop
      (𝓝 (∫⁻ ω, passed a b l (edge x) (edge y) (edge x) (edge y) ω ∂Pstd)) := by
  unfold crossPass
  refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
    (fun i => (check_meas b l).comp ((raySamples_meas x y).add measurable_const))
    ?_ (by simp) ?_
  · intro i
    apply ae_of_all
    intro ω
    unfold checkBoth
    dsimp only
    split <;> simp
  filter_upwards [cross_one_ray ha hab l hxy true hu hm,cross_one_ray ha hab l hxy false hu hm]
    with ω hx hy
  apply tendsto_const_nhds.congr'
  filter_upwards [hx,hy] with i h₁ h₂
  unfold checkBoth passed
  apply if_congr _ rfl rfl
  exact (and_congr h₁ h₂).symm

theorem crossRetained_limit (B : SmoothBasis) (ha : 0 < a) (hab : a < b) (l : ℕ)
    (hxy : x ≠ y) (hu : Tendsto u atTop (𝓝[>] 0)) (hm : Tendsto m atTop atTop) :
    Tendsto (fun i => crossRetained B a b x y (u i) l (m i)) atTop
      (𝓝 (correlation a b l (edge x) (edge y))) := by
  have hr : Tendsto (fun i => R (m i)) atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨R_top.comp hm,Eventually.of_forall (fun i => Rlt _)⟩
  have hk := mixed_limit hu hr hxy
  have hf := ENNReal.tendsto_ofReal ((hk.const_mul (a^2/4)).rexp)
  have h := ENNReal.Tendsto.mul hf (Or.inl (ENNReal.ofReal_pos.mpr (exp_pos _)).ne')
    (crossPass_limit ha hab l hxy hu hm) (Or.inr ENNReal.ofReal_ne_top)
  unfold correlation
  rw [show (a/2)^2 = a^2/4 by ring]
  apply h.congr'
  filter_upwards [small hu] with i hi
  exact (crossRetained_formula B a b x y hi.1 l (m i)).symm

end DiskDet.Semicircle
end
