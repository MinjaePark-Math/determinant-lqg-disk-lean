import DiskDet.VariationMatrix
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! ## VariationBessel -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))

variable {q : ℂ → ℝ} {M : ℝ}

theorem bounded_vector (hq : Measurable q) (hb : ∀ z, ‖q z‖ ≤ M) (i : ℕ) :
    ∃ v : Plain, ‖v‖ ≤ M ∧ ∀ j, ⟪areaMode hσ j,v⟫_ℝ = entry hσ q i j := by
  let x := areaMode hσ i
  let f (z : ℂ) := q z * x z
  have hf : MemLp f 2 volume :=
    (Lp.memLp x).of_le_mul (hq.aestronglyMeasurable.mul (Lp.memLp x).1) (c := M)
      (ae_of_all _ fun z => by rw [show f z = q z * x z from rfl,norm_mul]
                               exact mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _))
  let v := hf.toLp _
  have hv : ⇑v =ᵐ[volume] f := hf.coeFn_toLp
  refine ⟨v,?_,fun j => ?_⟩
  · calc
      ‖v‖ ≤ M * ‖x‖ := by
        apply Lp.norm_le_mul_norm_of_ae_le_mul
        filter_upwards [hv] with z hz
        rw [hz,show f z = q z * x z from rfl,norm_mul]
        exact mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)
      _ = _ := by rw [show ‖x‖ = 1 from (area_orthonormal hσ).norm_eq_one i,mul_one]
  · rw [L2.inner_def,entry,mixed]
    apply integral_congr_ae
    filter_upwards [hv] with z hz
    rw [hz,RCLike.inner_apply']
    simp [f,x]
    ring

theorem entry_row (hq : Measurable q) (hb : ∀ z, ‖q z‖ ≤ M) (i : ℕ) :
    Summable (fun j => entry hσ q i j ^2) ∧ ∑' j, entry hσ q i j ^2 ≤ M^2 := by
  obtain ⟨v,hv,he⟩ := bounded_vector hσ hq hb i
  have hs := (area_orthonormal hσ).inner_products_summable v
  have hl := ((area_orthonormal hσ).tsum_inner_products_le v).trans
    (pow_le_pow_left₀ (norm_nonneg _) hv 2)
  simpa only [he,Real.norm_eq_abs,sq_abs] using And.intro hs hl

theorem rate_sq : Summable (fun i => (rate hσ i)^2) := by
  have h := power_sum hσ (by norm_num : (1:ℝ) < 2)
  refine h.congr fun i => ?_
  rw [Real.rpow_neg (minMax_pos hσ i).le,Real.rpow_two,minMax_eq hσ,inv_pow,inv_inv]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## VariationSquare -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {τ : ℂ → ℝ} (hτ : ContinuousOn τ (closedBall 0 1))

def share (q : ℂ → ℝ) (p : ℕ × ℕ) :=
  rate hσ p.1 ^ 2 * entry hσ q p.1 p.2 ^ 2

def budget := ∑' i, (rate hσ i)^2

theorem row_bound (a : ℕ → ℝ) (ha : Summable (fun i => a i ^ 2))
    (e : ℕ → ℕ → ℝ) {M : ℝ}
    (he : ∀ i, Summable (fun j => e i j ^ 2) ∧ ∑' j, e i j ^ 2 ≤ M^2) :
    let f := fun p : ℕ × ℕ => a p.1 ^ 2 * e p.1 p.2 ^ 2
    Summable f ∧ ∑' p, f p ≤ (∑' i, a i ^ 2) * M^2 := by
  intro f
  have hn : 0 ≤ f := fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hb (i : ℕ) : ∑' j, f (i,j) ≤ a i ^ 2 * M^2 := by
    simp only [f,tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (he i).2 (sq_nonneg _)
  have h₁ : Summable (fun i => ∑' j, f (i,j)) :=
    Summable.of_nonneg_of_le (fun i => tsum_nonneg fun j => hn (i,j)) hb (ha.mul_right (M^2))
  have hs : Summable f := (summable_prod_of_nonneg hn).mpr
    ⟨fun i => (he i).1.mul_left (a i ^ 2),h₁⟩
  refine ⟨hs,?_⟩
  rw [hs.tsum_prod,← tsum_mul_right]
  exact h₁.tsum_le_tsum hb (ha.mul_right (M^2))

theorem share_sum {q : ℂ → ℝ} {M : ℝ} (hq : Measurable q) (hb : ∀ z, ‖q z‖ ≤ M) :
    Summable (share hσ q) ∧ ∑' p, share hσ q p ≤ budget hσ * M^2 :=
  row_bound (rate hσ) (rate_sq hσ) (entry hσ q) (entry_row hσ hq hb)

theorem parseval_mode (x : H0) :
    HasSum (fun i => ⟪x,modeVec hσ i⟫_ℝ^2) (‖x‖^2) := by
  have h := (modeBasis hσ).hasSum_inner_mul_inner x x
  rw [mode_basis_coe,real_inner_self_eq_norm_sq] at h
  exact h.congr_fun fun i => by rw [sq,real_inner_comm x]

theorem symmetric_bound (f d : ℕ × ℕ → ℝ) (hf : Summable f) {B : ℝ}
    (hl : ∑' p, f p ≤ B) (hn : 0 ≤ d) (he : ∀ p, d p ≤ f p + f p.swap)
    (u : ℕ → ℝ) (hu : ∀ i, HasSum (fun j => d (i,j)) (u i)) :
    Summable u ∧ ∑' i, u i ≤ 2 * B := by
  have hd := Summable.of_nonneg_of_le (fun p => hn p) he (hf.add hf.prod_symm)
  have hh := hd.hasSum.prod_fiberwise hu
  refine ⟨hh.summable,?_⟩
  rw [hh.tsum_eq]
  refine (hd.tsum_le_tsum he (hf.add hf.prod_symm)).trans ?_
  rw [hf.tsum_add hf.prod_symm,show (∑' p : ℕ × ℕ, f p.swap) = ∑' p, f p from
    (Equiv.prodComm ℕ ℕ).tsum_eq f,← two_mul]
  exact mul_le_mul_of_nonneg_left hl (by norm_num)

theorem delta_square {M : ℝ} (hb : ∀ z, ‖contrast σ τ z‖ ≤ M) :
    Summable (fun i => ‖deltaMode hσ hτ i‖^2) ∧
    ∑' i, ‖deltaMode hσ hτ i‖^2 ≤ 2 * budget hσ * M^2 := by
  obtain ⟨hs,hl⟩ := share_sum hσ (contrast_meas hσ hτ) hb
  rw [mul_assoc]
  exact symmetric_bound (share hσ (contrast σ τ))
    (fun p => ⟪deltaMode hσ hτ p.1,modeVec hσ p.2⟫_ℝ^2)
    hs hl (fun _ => sq_nonneg _) (fun p => matrix_square hσ hτ p.1 p.2)
    _ (fun i => parseval_mode hσ (deltaMode hσ hτ i))

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## VariationCross -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {τ : ℂ → ℝ} (hτ : ContinuousOn τ (closedBall 0 1))

def crossHeat (t : ℝ) (i : ℕ) :=
  ∑' j, Real.exp (-t * minMax τ j) * ⟪modeVec hσ i,modeVec hτ j⟫_ℝ^2

theorem cross_total {t : ℝ} (ht : 0 < t) :
    HasSum (crossHeat hσ hτ t) (heat τ t) := by
  let f := fun p : ℕ × ℕ => Real.exp (-t * minMax τ p.1) *
    ⟪modeVec hσ p.2,modeVec hτ p.1⟫_ℝ^2
  obtain ⟨_,_,hg⟩ := geometric_majorant hτ
  have hn : 0 ≤ f := fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hr (j : ℕ) : HasSum (fun i => f (j,i)) (Real.exp (-t * minMax τ j)) := by
    have h := (parseval_mode hσ (modeVec hτ j)).mul_left (Real.exp (-t * minMax τ j))
    rw [mode_unit,one_pow,mul_one] at h
    exact h.congr_fun fun i => by dsimp only [f]; rw [real_inner_comm]
  have hs := (hg t ht).1
  have hf : Summable f := (summable_prod_of_nonneg hn).mpr
    ⟨fun i => (hr i).summable,hs.congr fun i => (hr i).tsum_eq.symm⟩
  have he : HasSum f (heat τ t) := by
    have he := (hf.hasSum.prod_fiberwise hr).unique hs.hasSum
    rw [heat,← he]
    exact hf.hasSum
  exact ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr he).prod_fiberwise
    fun i => (hf.prod_symm.prod_factor i).hasSum

theorem cross_row {t : ℝ} (ht : 0 < t) (i : ℕ) :
    HasSum (fun j => profile t (rate hτ j) * ⟪modeVec hσ i,modeVec hτ j⟫_ℝ^2)
      (crossHeat hσ hτ t i) := by
  obtain ⟨_,_,h⟩ := geometric_majorant hτ
  have hs : Summable (fun j => Real.exp (-t * minMax τ j) * ⟪modeVec hσ i,modeVec hτ j⟫_ℝ^2) := by
    apply Summable.of_nonneg_of_le (fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      _ (h t ht).1
    intro j
    apply mul_le_of_le_one_right (Real.exp_pos _).le
    have hh := norm_inner_le_norm (𝕜 := ℝ) (modeVec hσ i) (modeVec hτ j)
    rw [mode_unit,mode_unit,one_mul,Real.norm_eq_abs] at hh
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hh
  apply hs.hasSum.congr_fun
  intro j
  rw [profile,div_eq_mul_inv,minMax_eq hτ]

theorem cross_diff (i j : ℕ) :
    ⟪deltaMode hσ hτ i,modeVec hτ j⟫_ℝ =
    (rate hτ j - rate hσ i) * ⟪modeVec hσ i,modeVec hτ j⟫_ℝ := by
  have he : ⟪green hτ (modeVec hσ i),modeVec hτ j⟫_ℝ =
    ⟪modeVec hσ i,green hτ (modeVec hτ j)⟫_ℝ := green_symm hτ _ _
  rw [deltaMode,inner_sub_left,he,mode_eq,mode_eq,real_inner_smul_left,
    real_inner_smul_right,sub_mul]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## VariationRemainder -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {τ : ℂ → ℝ} (hτ : ContinuousOn τ (closedBall 0 1))

theorem profile_error {t x y : ℝ} (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) (a : ℝ) :
    ‖profile t y * a^2 - profile t x * a^2 - slopeAt t x * ((y-x)*a*a)‖ ≤
      36 / t^2 * ((y-x)*a)^2 := by
  rw [show profile t y * a^2 - profile t x * a^2 - slopeAt t x * ((y-x)*a*a) =
    (profile t y - profile t x - slopeAt t x * (y-x)) * a^2 by ring,
    norm_mul,Real.norm_eq_abs (a^2),abs_of_nonneg (sq_nonneg a),mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (profile_taylor ht hx hy) (sq_nonneg _)

theorem mode_pair_sum (x y : H0) :
    HasSum (fun j => ⟪x,modeVec hσ j⟫_ℝ * ⟪y,modeVec hσ j⟫_ℝ) ⟪x,y⟫_ℝ := by
  have h := (modeBasis hσ).hasSum_inner_mul_inner x y
  rw [mode_basis_coe] at h
  exact h.congr_fun fun j => by rw [real_inner_comm y]

theorem trace_row_error {t : ℝ} (ht : 0 < t) (i : ℕ) :
    ‖crossHeat hσ hτ t i - Real.exp (-t * minMax σ i) -
      slopeAt t (rate hσ i) * ⟪deltaMode hσ hτ i,modeVec hσ i⟫_ℝ‖ ≤
      36 / t^2 * ‖deltaMode hσ hτ i‖^2 := by
  have hp := (parseval_mode hτ (modeVec hσ i)).mul_left (profile t (rate hσ i))
  rw [mode_unit,one_pow,mul_one] at hp
  have hd := (mode_pair_sum hτ (deltaMode hσ hτ i) (modeVec hσ i)).mul_left (slopeAt t (rate hσ i))
  have he : Real.exp (-t * minMax σ i) = profile t (rate hσ i) := by
    rw [minMax_eq hσ,profile,div_eq_mul_inv]
  rw [he]
  apply (((cross_row hσ hτ ht i).sub hp).sub hd).norm_le_of_bounded
    ((parseval_mode hτ (deltaMode hσ hτ i)).mul_left (36 / t^2))
  intro j
  simp only [cross_diff]
  exact profile_error ht (rate_pos hσ i) (rate_pos hτ j) _

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## VariationTrace -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {τ : ℂ → ℝ} (hτ : ContinuousOn τ (closedBall 0 1))

def flux (q : ℂ → ℝ) (t : ℝ) := -t * deriv (localHeat hσ q) t

theorem flux_sum {q : ℂ → ℝ} {M : ℝ} (hq : Measurable q) (hb : ∀ z, ‖q z‖ ≤ M)
    {t : ℝ} (ht : 0 < t) : HasSum
      (fun i => t * (minMax σ i * Real.exp (-t * minMax σ i)) * coefficientAt hσ q i)
      (flux hσ q t) := by
  let f (i : ℕ) := -minMax σ i * Real.exp (-t * minMax σ i) * coefficientAt hσ q i
  have hs : Summable f := by
    apply Summable.of_norm_bounded ((heat_derivative hσ ht).2.summable.mul_right M)
    intro i
    have hp := minMax_pos hσ i
    dsimp only [f]
    rw [norm_mul,norm_mul,norm_neg,Real.norm_eq_abs,abs_of_pos hp,
      Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (coefficient_bound hσ hq hb i) (by positivity)
  rw [flux,(local_derivative hσ hq hb ht).deriv]
  apply (hs.hasSum.mul_left (-t)).congr_fun
  intro i
  dsimp only [f]
  ring

theorem delta_sum {M : ℝ} (hb : ∀ z, ‖contrast σ τ z‖ ≤ M)
    {t : ℝ} (ht : 0 < t) : HasSum
      (fun i => slopeAt t (rate hσ i) * ⟪deltaMode hσ hτ i,modeVec hσ i⟫_ℝ)
      (flux hσ (contrast σ τ) t) := by
  apply (flux_sum hσ (contrast_meas hσ hτ) hb ht).congr_fun
  intro i
  rw [slopeAt,profile,matrix_diagonal,minMax_eq hσ,div_eq_mul_inv]
  have hp := rate_pos hσ i
  field_simp

include hτ in
theorem trace_taylor {M : ℝ} (hb : ∀ z, ‖contrast σ τ z‖ ≤ M)
    {t : ℝ} (ht : 0 < t) :
    ‖heat τ t - heat σ t - flux hσ (contrast σ τ) t‖ ≤ 36 / t^2 * (2 * budget hσ * M^2) := by
  obtain ⟨_,_,hg⟩ := geometric_majorant hσ
  have hh : HasSum (fun i => Real.exp (-t * minMax σ i)) (heat σ t) := (hg t ht).1.hasSum
  obtain ⟨hs,hl⟩ := delta_square hσ hτ hb
  exact ((((cross_total hσ hτ ht).sub hh).sub (delta_sum hσ hτ hb ht)).norm_le_of_bounded
    (hs.hasSum.mul_left (36/t^2)) (trace_row_error hσ hτ ht)).trans
      (mul_le_mul_of_nonneg_left hl (by positivity))

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## VariationFlux -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))

variable {q p : ℂ → ℝ} {M N C : ℝ}

theorem coefficient_error (hp : Measurable p) (hp' : ∀ z, ‖p z‖ ≤ N)
    (hq : Measurable q) (hq' : ∀ z, ‖q z‖ ≤ M)
    (a : ℝ) (he : ∀ z, ‖p z - a * q z‖ ≤ C) (i : ℕ) :
    ‖coefficientAt hσ p i - a * coefficientAt hσ q i‖ ≤ C := by
  have hi := (Lp.memLp (areaMode hσ i)).integrable_sq
  have heq : coefficientAt hσ p i - a * coefficientAt hσ q i =
      coefficientAt hσ (fun z => p z - a * q z) i := by
    unfold coefficientAt
    rw [← integral_const_mul,← integral_sub (probe_integrable hp hp' hi)
      ((probe_integrable hq hq' hi).const_mul a)]
    apply integral_congr_ae
    filter_upwards with z
    ring
  rw [heq]
  exact coefficient_bound hσ (hp.sub (measurable_const.mul hq)) he i

theorem flux_error (hp : Measurable p) (hp' : ∀ z, ‖p z‖ ≤ N)
    (hq : Measurable q) (hq' : ∀ z, ‖q z‖ ≤ M)
    (a : ℝ) (he : ∀ z, ‖p z - a * q z‖ ≤ C)
    {t : ℝ} (ht : 0 < t) :
    ‖flux hσ p t - a * flux hσ q t‖ ≤ t * (-deriv (heat σ) t) * C := by
  apply ((flux_sum hσ hp hp' ht).sub ((flux_sum hσ hq hq' ht).mul_left a)).norm_le_of_bounded
    (((heat_derivative hσ ht).2.mul_left t).mul_right C)
  intro i
  have hv := mul_pos ht (mul_pos (minMax_pos hσ i) (Real.exp_pos (-t * minMax σ i)))
  rw [mul_left_comm a,← mul_sub,norm_mul,Real.norm_eq_abs,abs_of_pos hv]
  exact mul_le_mul_of_nonneg_left (coefficient_error hσ hp hp' hq hq' a he i) hv.le

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## VariationDirection -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {q : ℂ → ℝ} (hq : ContinuousOn q (closedBall 0 1))

def line (σ q : ℂ → ℝ) (s : ℝ) (z : ℂ) := σ z + s * q z

def diskProbe (q : ℂ → ℝ) := (closedBall (0:ℂ) 1).indicator q

include hσ hq in
theorem line_cont (s : ℝ) : ContinuousOn (line σ q s) (closedBall 0 1) :=
  hσ.add (continuousOn_const.mul hq)

include hq in
theorem probe_meas : Measurable (diskProbe q) := by
  classical
  exact hq.measurable_piecewise continuousOn_const measurableSet_closedBall

include hq in
theorem probe_bounded : ∃ M : ℝ, 0 < M ∧ ∀ z, ‖diskProbe q z‖ ≤ M := by
  obtain ⟨C,h⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hq
  refine ⟨|C|+1,by positivity,fun z => ?_⟩
  unfold diskProbe
  by_cases hz : z ∈ closedBall (0:ℂ) 1
  · rw [indicator_of_mem hz]
    exact (h z hz).trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
  · rw [indicator_of_notMem hz,norm_zero]
    positivity

theorem contrast_line (σ q : ℂ → ℝ) (s : ℝ) (z : ℂ) :
    contrast σ (line σ q s) z = Real.exp (2*s * diskProbe q z) - 1 := by
  by_cases hz : z ∈ closedBall (0:ℂ) 1
  · rw [contrast_value z hz,line,add_sub_cancel_left,mul_assoc,diskProbe,indicator_of_mem hz]
  · simp [contrast,densityRoot,hz,diskProbe]

theorem flux_probe (q : ℂ → ℝ) (t : ℝ) :
    flux hσ (diskProbe q) t = flux hσ q t := by
  have h : localHeat hσ (diskProbe q) = localHeat hσ q := by
    funext s
    apply integral_congr_ae
    filter_upwards [diagonal_supported hσ s] with z hz
    by_cases hd : z ∈ D
    · rw [diskProbe,indicator_of_mem (ball_subset_closedBall hd)]
    · rw [hz hd,mul_zero,mul_zero]
  rw [flux,h,flux]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## VariationLinear -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {q : ℂ → ℝ} (hq : ContinuousOn q (closedBall 0 1))

theorem contrast_small {M s : ℝ} (hb : ∀ z, ‖diskProbe q z‖ ≤ M)
    (hs : 2 * |s| * M ≤ 1) (z : ℂ) :
    ‖contrast σ (line σ q s) z‖ ≤ 2 * (2 * |s| * M) ∧
    ‖contrast σ (line σ q s) z - 2*s * diskProbe q z‖ ≤ (2 * |s| * M)^2 := by
  have hh : |2*s * diskProbe q z| ≤ 2 * |s| * M := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (by rw [← Real.norm_eq_abs]; exact hb z) (by positivity)
  rw [contrast_line,Real.norm_eq_abs,Real.norm_eq_abs]
  refine ⟨(Real.abs_exp_sub_one_le (hh.trans hs)).trans
    (mul_le_mul_of_nonneg_left hh (by norm_num)),?_⟩
  exact (Real.abs_exp_sub_one_sub_id_le (hh.trans hs)).trans
    (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2)

include hq in
theorem heat_remainder {t : ℝ} (ht : 0 < t) {M s : ℝ} (hb : ∀ z, ‖diskProbe q z‖ ≤ M)
    (hs : 2 * |s| * M ≤ 1) :
    ‖heat (line σ q s) t - heat σ t - s * (2 * flux hσ q t)‖ ≤
      (36 / t^2 * (2 * budget hσ * (4*M)^2) +
       t * (-deriv (heat σ) t) * (2*M)^2) * s^2 := by
  have hc := line_cont hσ hq s
  have hh := contrast_small (σ := σ) hb hs
  have h₁ := trace_taylor hσ hc (fun z => (hh z).1) ht
  have h₂ := flux_error hσ (contrast_meas hσ hc) (fun z => (hh z).1)
    (probe_meas hq) hb (2*s) (fun z => (hh z).2) ht
  rw [flux_probe] at h₂
  have h := (norm_add_le _ _).trans (add_le_add h₁ h₂)
  rw [sub_add_sub_cancel,show 2*s * flux hσ q t = s * (2 * flux hσ q t) by ring] at h
  apply h.trans_eq
  simp only [mul_pow,sq_abs]
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## VariationHeat -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {q : ℂ → ℝ} (hq : ContinuousOn q (closedBall 0 1))

theorem line_add (σ q : ℂ → ℝ) (r s : ℝ) :
    line σ q (r+s) = line (line σ q r) q s := by
  funext z
  simp only [line,add_mul,add_assoc]

include hq in
theorem heat_first_variation {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => heat (line σ q s) t) (2 * flux hσ q t) 0 := by
  obtain ⟨M,_,hb⟩ := probe_bounded hq
  have hs : ∀ᶠ s : ℝ in 𝓝 0, 2 * |s| * M < 1 := by
    have hc : Continuous (fun s : ℝ => 2 * |s| * M) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simp))
  have hz : line σ q 0 = σ := by funext z; simp [line]
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine (Asymptotics.IsBigO.of_bound
    (36 / t^2 * (2 * budget hσ * (4*M)^2) + t * (-deriv (heat σ) t) * (2*M)^2) ?_).trans_isLittleO
      (Asymptotics.isLittleO_pow_id (by norm_num : 1 < 2))
  filter_upwards [hs] with s h
  rw [zero_add,hz,smul_eq_mul,Real.norm_eq_abs (s^2),abs_of_nonneg (sq_nonneg s)]
  exact heat_remainder hσ hq ht hb h.le

/-- Conformal variation of the actual heat trace. The right side differentiates
the localized trace in time. No differentiability of eigenvectors is assumed. -/
theorem conformal_heat {t : ℝ} (ht : 0 < t) (r : ℝ) :
    HasDerivAt (fun s => heat (line σ q s) t)
      (-2*t * deriv (localHeat (line_cont hσ hq r) q) t) r := by
  have h := heat_first_variation (line_cont hσ hq r) hq ht
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at h ⊢
  have hz : line (line σ q r) q 0 = line σ q r := by funext z; simp [line]
  simp only [zero_add,hz,flux,← mul_assoc,mul_neg,neg_mul] at h
  simp only [line_add σ q r,neg_mul]
  exact h

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## MellinProbe -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {s : ℂ} {q : ℂ → ℝ} {M : ℝ}

def localZeta (q : ℂ → ℝ) (s : ℂ) :=
  ∑' i, term σ i s * (coefficientAt hσ q i : ℂ)

theorem local_absolute (hs : 1 < s.re) (hq : Measurable q) (hb : ∀ z, ‖q z‖ ≤ M) :
    Summable (fun i => ‖term σ i s * (coefficientAt hσ q i : ℂ)‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    ((zeta_sum hσ hs).mul_right M)
  intro i
  rw [norm_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (coefficient_bound hσ hq hb i) (norm_nonneg _)

theorem local_constant (s : ℂ) : localZeta hσ (fun _ => 1) s = zeta σ s := by
  simp only [localZeta,coefficientAt,one_mul,unit_integral,Complex.ofReal_one,mul_one,zeta]

theorem local_zeta_probe (q : ℂ → ℝ) (s : ℂ) :
    localZeta hσ (diskProbe q) s = localZeta hσ q s := by
  apply tsum_congr
  intro i
  suffices h : coefficientAt hσ (diskProbe q) i = coefficientAt hσ q i by rw [h]
  apply integral_congr_ae
  filter_upwards [(disk_support hσ _).mp (area_mem hσ i)] with z hz
  by_cases hd : z ∈ D
  · rw [diskProbe,indicator_of_mem (ball_subset_closedBall hd)]
  · rw [hz hd,zero_pow (by decide : 2 ≠ 0),mul_zero,mul_zero]

def transform (s : ℂ) (f : ℝ → ℝ) (t : ℝ) := (t : ℂ) ^ (s-1) * (f t : ℂ)

theorem kernel_eq (s : ℂ) (r t : ℝ) :
    kernel s r t = (t : ℂ) ^ (s-1) * (Real.exp (-t*r) : ℂ) := by
  rw [kernel,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,neg_mul,
    mul_comm (t:ℂ)]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## MellinIntegral -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {s : ℂ} {q : ℂ → ℝ} {M : ℝ}

theorem transform_heat (σ : ℂ → ℝ) (s : ℂ) (t : ℝ) :
    transform s (heat σ) t = ∑' i, kernel s (minMax σ i) t := by
  simp only [transform,heat,kernel_eq,Complex.ofReal_tsum,tsum_mul_left]

include hσ in
theorem transform_integrable (hs : 1 < s.re) :
    IntegrableOn (transform s (heat σ)) (Ioi 0) := by
  have hp := zero_lt_one.trans hs
  have hi (i : ℕ) := gamma_integrable hp (minMax_pos hσ i)
  let F := fun t => ∑' i, ‖kernel s (minMax σ i) t‖
  have hf : IntegrableOn F (Ioi 0) := by
    by_contra hn
    have h := integral_undef hn
    have he := integral_tsum_of_summable_integral_norm (fun i => (hi i).norm)
      (by simpa only [norm_norm] using mellin_norm hσ hs)
    have hpos : 0 < ∑' i, ∫ t in Ioi (0:ℝ), ‖kernel s (minMax σ i) t‖ := by
      refine (mellin_norm hσ hs).tsum_pos
        (fun _ => integral_nonneg fun _ => norm_nonneg _) 0 ?_
      rw [gamma_norm hp (minMax_pos hσ 0)]
      exact mul_pos (Real.rpow_pos_of_pos (minMax_pos hσ 0) _) (Real.Gamma_pos_of_pos hp)
    exact hpos.ne' (he.trans h)
  have he : (fun t => ‖transform s (heat σ) t‖) =ᵐ[volume.restrict (Ioi 0)] F := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have hn : 0 ≤ ∑' i, Real.exp (-t * minMax σ i) := tsum_nonneg (fun i => (Real.exp_pos (-t * minMax σ i)).le)
    simp only [transform,heat,F,kernel_eq,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hn,abs_of_pos (Real.exp_pos _),tsum_mul_left]
  apply (integrable_norm_iff _).mp (hf.congr he.symm)
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
  intro t ht
  have hsl : (t : ℂ) ∈ Complex.slitPlane := by
    simp [Complex.mem_slitPlane_iff,show 0 < t from ht]
  exact ((Complex.continuous_ofReal.continuousAt.cpow continuousAt_const hsl).mul
    (Complex.continuous_ofReal.continuousAt.comp
      (heat_derivative hσ ht).1.continuousAt)).continuousWithinAt

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## MellinLocalized -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {s : ℂ} {q : ℂ → ℝ} {M : ℝ}

theorem local_mellin (hs : 1 < s.re) (hq : Measurable q) (hb : ∀ z, ‖q z‖ ≤ M) :
    (∫ t in Ioi (0:ℝ), transform s (localHeat hσ q) t) =
      localZeta hσ q s * Complex.Gamma s := by
  let F (i : ℕ) (t : ℝ) := kernel s (minMax σ i) t * (coefficientAt hσ q i : ℂ)
  have hp := zero_lt_one.trans hs
  have hi (i : ℕ) : IntegrableOn (F i) (Ioi 0) :=
    (gamma_integrable hp (minMax_pos hσ i)).mul_const _
  have he : Summable (fun i => ∫ t in Ioi (0:ℝ), ‖F i t‖) := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _)
      ?_ ((mellin_norm hσ hs).mul_right M)
    intro i
    simp only [F,norm_mul,Complex.norm_real,integral_mul_const]
    exact mul_le_mul_of_nonneg_left (coefficient_bound hσ hq hb i)
      (integral_nonneg fun _ => norm_nonneg _)
  have hh (i : ℕ) : term σ i s * (coefficientAt hσ q i : ℂ) * Complex.Gamma s =
      ∫ t in Ioi (0:ℝ), F i t := by
    unfold F
    rw [integral_mul_const,gamma_term hp (minMax_pos hσ i),term]
    ring
  rw [localZeta,← tsum_mul_right]
  simp_rw [hh]
  rw [integral_tsum_of_summable_integral_norm hi he]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have h : localHeat hσ q t =
      ∑' i, Real.exp (-t * minMax σ i) * coefficientAt hσ q i :=
    (probe_diagonal hσ hq hb ht).tsum_eq.symm
  dsimp only [transform]
  rw [h,Complex.ofReal_tsum,← tsum_mul_left]
  apply tsum_congr
  intro i
  simp only [F,kernel_eq,Complex.ofReal_mul,mul_assoc]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## MellinShift -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {s : ℂ} {q : ℂ → ℝ} {M : ℝ}

theorem shift_kernel (s : ℂ) (r : ℝ) {t : ℝ} (ht : 0 < t) :
    kernel (s+1) r t = kernel s r t * (t : ℂ) := by
  have hn : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [kernel,kernel,add_sub_cancel_right,Complex.cpow_sub _ _ hn,Complex.cpow_one]
  field_simp

theorem shift_gamma (hs : 1 < s.re) {r : ℝ} (hr : 0 < r) :
    (∫ t in Ioi (0:ℝ), kernel (s+1) r t) * (r:ℂ) =
      (r:ℂ)^(-s) * (s * Complex.Gamma s) := by
  have hp : 0 < (s+1).re := by rw [Complex.add_re,Complex.one_re]; linarith
  have hn : s ≠ 0 := fun h => by simp [h] at hs; linarith
  have hr' := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [gamma_term hp hr,Complex.Gamma_add_one _ hn,neg_add,← sub_eq_add_neg,
    Complex.cpow_sub _ _ hr',Complex.cpow_one]
  field_simp

theorem shift_norm (hs : 1 < s.re) {r : ℝ} (hr : 0 < r) :
    (∫ t in Ioi (0:ℝ), ‖kernel (s+1) r t‖) * r =
      r^(-s.re) * Real.Gamma (s.re+1) := by
  have hp : 0 < (s+1).re := by rw [Complex.add_re,Complex.one_re]; linarith
  rw [gamma_norm hp hr,Complex.add_re,Complex.one_re,neg_add,← sub_eq_add_neg,
    Real.rpow_sub hr,Real.rpow_one]
  field_simp

theorem shift_expense (hs : 1 < s.re) (hq : Measurable q) (hb : ∀ z, ‖q z‖ ≤ M) :
    Summable (fun i => ∫ t in Ioi (0:ℝ),
      ‖kernel (s+1) (minMax σ i) t * (minMax σ i : ℂ) * (coefficientAt hσ q i : ℂ)‖) := by
  refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _)
    ?_ (((power_sum hσ hs).mul_right (Real.Gamma (s.re+1))).mul_right M)
  intro i
  have hp := minMax_pos hσ i
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs (minMax σ i),abs_of_pos hp,
    integral_mul_const,shift_norm hs hp]
  exact mul_le_mul_of_nonneg_left (coefficient_bound hσ hq hb i)
    (mul_nonneg (Real.rpow_nonneg hp.le _) (Real.Gamma_pos_of_pos (by linarith)).le)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## MellinFlux -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {s : ℂ} {q : ℂ → ℝ} {M : ℝ}

theorem transform_flux (s : ℂ) (hq : Measurable q) (hb : ∀ z, ‖q z‖ ≤ M)
    {t : ℝ} (ht : 0 < t) :
    transform s (flux hσ q) t =
    ∑' i, kernel (s+1) (minMax σ i) t * (minMax σ i : ℂ) * (coefficientAt hσ q i : ℂ) := by
  rw [transform,← (flux_sum hσ hq hb ht).tsum_eq,Complex.ofReal_tsum,← tsum_mul_left]
  apply tsum_congr
  intro i
  rw [shift_kernel _ _ ht,kernel_eq]
  simp only [Complex.ofReal_mul]
  ring

theorem flux_mellin (hs : 1 < s.re) (hq : Measurable q) (hb : ∀ z, ‖q z‖ ≤ M) :
    (∫ t in Ioi (0:ℝ), transform s (flux hσ q) t) =
      localZeta hσ q s * (s * Complex.Gamma s) := by
  let F (i : ℕ) (t : ℝ) := kernel (s+1) (minMax σ i) t * (minMax σ i : ℂ) *
    (coefficientAt hσ q i : ℂ)
  have hp : 0 < (s+1).re := by rw [Complex.add_re,Complex.one_re]; linarith
  have hi (i : ℕ) : IntegrableOn (F i) (Ioi 0) :=
    ((gamma_integrable hp (minMax_pos hσ i)).mul_const _).mul_const _
  have hh (i : ℕ) : term σ i s * (coefficientAt hσ q i : ℂ) * (s * Complex.Gamma s) =
      ∫ t in Ioi (0:ℝ), F i t := by
    unfold F
    rw [integral_mul_const,integral_mul_const,shift_gamma hs (minMax_pos hσ i),term]
    ring
  rw [localZeta,← tsum_mul_right]
  simp_rw [hh]
  rw [integral_tsum_of_summable_integral_norm hi (shift_expense hσ hs hq hb)]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht => transform_flux hσ s hq hb ht

theorem disk_flux_mellin (hs : 1 < s.re) (hq : ContinuousOn q (closedBall 0 1)) :
    (∫ t in Ioi (0:ℝ), transform s (flux hσ q) t) =
      localZeta hσ q s * (s * Complex.Gamma s) := by
  obtain ⟨_,_,hb⟩ := probe_bounded hq
  have h := flux_mellin hσ hs (probe_meas hq) hb
  rwa [local_zeta_probe,show flux hσ (diskProbe q) = flux hσ q from funext (flux_probe hσ q)] at h

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## MellinMajorant -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {s : ℂ} {q : ℂ → ℝ} {M : ℝ}

theorem flux_bound (hq : Measurable q) (hb : ∀ z, ‖q z‖ ≤ M)
    {t : ℝ} (ht : 0 < t) :
    ‖flux hσ q t‖ ≤ 2 * heat σ (t/2) * M := by
  obtain ⟨_,_,h⟩ := geometric_majorant hσ
  have hs : HasSum (fun i => Real.exp (-(t/2) * minMax σ i)) (heat σ (t/2)) :=
    (h _ (half_pos ht)).1.hasSum
  apply (flux_sum hσ hq hb ht).norm_le_of_bounded ((hs.mul_left 2).mul_right M)
  intro i
  have hp := minMax_pos hσ i
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (by positivity :
    0 < t * (minMax σ i * Real.exp (-t * minMax σ i)))]
  refine mul_le_mul ?_ (coefficient_bound hσ hq hb i) (norm_nonneg _) (by positivity)
  have hh : t * minMax σ i ≤ 2 * Real.exp (t/2 * minMax σ i) := by
    linarith [Real.add_one_le_exp (t/2 * minMax σ i)]
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← Real.exp_add]
  ring_nf

def halfShift := Real.log 2 / 2

include hσ in
theorem half_time (t : ℝ) : heat σ (t/2) = heat (shift σ halfShift) t := by
  rw [heat_shifted hσ,halfShift,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 2),div_eq_mul_inv]

theorem uniform_flux (hq : ContinuousOn q (closedBall 0 1)) (hM : 0 < M)
    (hb : ∀ z, ‖diskProbe q z‖ ≤ M) {r : ℝ} (hr : ‖r‖ ≤ 1) {t : ℝ} (ht : 0 < t) :
    ‖flux (line_cont hσ hq r) q t‖ ≤
      2 * heat (shift σ (M+halfShift)) t * M := by
  rw [← flux_probe _ q]
  refine (flux_bound (line_cont hσ hq r) (probe_meas hq) hb ht).trans ?_
  rw [half_time (line_cont hσ hq r)]
  apply mul_le_mul_of_nonneg_right _ hM.le
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply heat_order ((line_cont hσ hq r).add continuousOn_const)
    (hσ.add continuousOn_const) _ ht
  intro z hz
  have hv := hb z
  rw [diskProbe,indicator_of_mem (ball_subset_closedBall hz)] at hv
  have he := (le_abs_self (r * q z)).trans (show |r * q z| ≤ M by
    rw [← Real.norm_eq_abs,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans hv)
  change σ z + r * q z + halfShift ≤ σ z + (M + halfShift)
  linarith

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## MellinFamily -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {q : ℂ → ℝ} (hq : ContinuousOn q (closedBall 0 1))

def pathKernel (σ q : ℂ → ℝ) (s : ℂ) (r t : ℝ) :=
  transform s (heat (line σ q r)) t

def pathVelocity (s : ℂ) (r t : ℝ) :=
  (2:ℂ) * transform s (flux (line_cont hσ hq r) q) t

theorem velocity_meas (s : ℂ) (r : ℝ) : Measurable (pathVelocity hσ hq s r) := by
  unfold pathVelocity transform flux
  fun_prop

theorem path_diff (s : ℂ) (r : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => pathKernel σ q s u t) (pathVelocity hσ hq s r t) r := by
  have h := (conformal_heat hσ hq ht r).ofReal_comp.const_mul ((t:ℂ)^(s-1))
  convert h using 1
  unfold pathVelocity transform flux
  push_cast
  ring

theorem path_bound (s : ℂ) {M : ℝ} (hM : 0 < M) (hb : ∀ z, ‖diskProbe q z‖ ≤ M)
    {r : ℝ} (hr : ‖r‖ ≤ 1) {t : ℝ} (ht : 0 < t) :
    ‖pathVelocity hσ hq s r t‖ ≤
      4 * M * ‖transform s (heat (shift σ (M+halfShift))) t‖ := by
  unfold pathVelocity transform
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (uniform_flux hσ hq hM hb hr ht) (norm_nonneg _))
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [Real.norm_eq_abs,abs_of_pos ((heat_bound (σ := shift σ (M+halfShift))
    (hσ.add continuousOn_const)).choose_spec.2 t ht).1]
  exact le_of_eq (by ring)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## MellinDifferentiate -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {q : ℂ → ℝ} (hq : ContinuousOn q (closedBall 0 1))

variable {s : ℂ}

theorem path_integral (hs : 1 < s.re) :
    HasDerivAt (fun r => ∫ t in Ioi (0:ℝ), pathKernel σ q s r t)
      (∫ t in Ioi (0:ℝ), pathVelocity hσ hq s 0 t) 0 := by
  obtain ⟨M,hM,hb⟩ := probe_bounded hq
  let b (t : ℝ) := 4 * M * ‖transform s (heat (shift σ (M+halfShift))) t‖
  have hb' : IntegrableOn b (Ioi 0) :=
    (transform_integrable (σ := shift σ (M+halfShift)) (hσ.add continuousOn_const) hs).norm.const_mul _
  have hi (r : ℝ) : IntegrableOn (pathKernel σ q s r) (Ioi 0) :=
    transform_integrable (line_cont hσ hq r) hs
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := pathKernel σ q s) (F' := pathVelocity hσ hq s) (x₀ := (0:ℝ))
    one_pos (Eventually.of_forall fun r => (hi r).1) (hi 0)
    (velocity_meas hσ hq s 0).aestronglyMeasurable ?_ hb' ?_).2
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    intro r hr
    exact path_bound hσ hq s hM hb (mem_ball_zero_iff.mp hr).le ht
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact fun r _ => path_diff hσ hq s r ht

theorem localZeta_eq {τ : ℂ → ℝ} (hτ : ContinuousOn τ (closedBall 0 1))
    (e : τ = σ) (q : ℂ → ℝ) (s : ℂ) : localZeta hτ q s = localZeta hσ q s := by
  subst τ
  rfl

theorem velocity_integral (hs : 1 < s.re) :
    (∫ t in Ioi (0:ℝ), pathVelocity hσ hq s 0 t) =
      (2*s * localZeta hσ q s) * Complex.Gamma s := by
  unfold pathVelocity
  rw [integral_const_mul,disk_flux_mellin (line_cont hσ hq 0) hs hq]
  have hz : line σ q 0 = σ := by funext z; simp [line]
  rw [localZeta_eq hσ (line_cont hσ hq 0) hz q s]
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## MellinVariation -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {q : ℂ → ℝ} (hq : ContinuousOn q (closedBall 0 1))

variable {s : ℂ}

include hq in
theorem zeta_first_variation (hs : 1 < s.re) :
    HasDerivAt (fun r => zeta (line σ q r) s) (2*s * localZeta hσ q s) 0 := by
  have hg := Complex.Gamma_ne_zero_of_re_pos (zero_lt_one.trans hs)
  have he (r : ℝ) : (∫ t in Ioi (0:ℝ), pathKernel σ q s r t) =
      zeta (line σ q r) s * Complex.Gamma s := mellin (line_cont hσ hq r) hs
  have h := (path_integral hσ hq hs).div_const (Complex.Gamma s)
  simp only [he,velocity_integral hσ hq hs,mul_div_cancel_right₀ _ hg] at h
  exact h

/-- Conformal differentiation of the Dirichlet zeta function in the open
half-plane of convergence, with multiplicity. -/
theorem conformal_zeta (hs : 1 < s.re) (r : ℝ) :
    HasDerivAt (fun u => zeta (line σ q u) s)
      (2*s * localZeta (line_cont hσ hq r) q s) r := by
  have h := zeta_first_variation (line_cont hσ hq r) hq hs
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at h ⊢
  have hz : line (line σ q r) q 0 = line σ q r := by funext z; simp [line]
  simp only [zero_add,hz] at h
  simp only [line_add σ q r]
  exact h

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## MellinUniform -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {q : ℂ → ℝ} (hq : ContinuousOn q (closedBall 0 1))

variable {s : ℂ} {M : ℝ}

theorem local_majorant (hs : 1 < s.re)
    (hM : 0 < M) (hb : ∀ z, ‖diskProbe q z‖ ≤ M)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    ‖localZeta (line_cont hσ hq r) q s‖ ≤
      ∑' i, ‖term (shift σ M) i s‖ * M := by
  let h := line_cont hσ hq r
  have hm : ContinuousOn (shift σ M) (closedBall 0 1) := hσ.add continuousOn_const
  have he (i : ℕ) : minMax (shift σ M) i ≤ minMax (line σ q r) i := by
    have ht (z) (hz : z ∈ D) : line σ q r z ≤ shift σ M z + 0 := by
      have hv := hb z
      rw [diskProbe,indicator_of_mem (ball_subset_closedBall hz),Real.norm_eq_abs] at hv
      rw [line,shift,add_zero]
      exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans hv) hr.1).trans (mul_le_of_le_one_left hM.le hr.2))
    simpa using compare h hm ht i
  rw [← local_zeta_probe h q s]
  apply (local_absolute h hs (probe_meas hq) hb).of_norm.hasSum.norm_le_of_bounded
    ((zeta_sum hm hs).mul_right M).hasSum
  intro i
  rw [norm_mul,Complex.norm_real,norm_term h,norm_term hm]
  apply mul_le_mul _ (coefficient_bound h (probe_meas hq) hb i) (norm_nonneg _)
    (Real.rpow_nonneg (minMax_pos hm i).le _)
  rw [Real.rpow_neg (minMax_pos h i).le,Real.rpow_neg (minMax_pos hm i).le]
  exact inv_anti₀ (Real.rpow_pos_of_pos (minMax_pos hm i) _)
    (Real.rpow_le_rpow (minMax_pos hm i).le (he i) (zero_lt_one.trans hs).le)

theorem zeta_rate_meas (hs : 1 < s.re) :
    Measurable (fun r => 2*s * localZeta (line_cont hσ hq r) q s) := by
  have he : (fun r => 2*s * localZeta (line_cont hσ hq r) q s) =
      deriv (fun u => zeta (line σ q u) s) :=
    funext fun r => (conformal_zeta hσ hq hs r).deriv.symm
  rw [he]
  exact measurable_deriv _

end DiskDet.Sobolev.DirichletHeat

end
end
