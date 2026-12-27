import DiskDet.SobolevDisk
import DiskDet.DiameterRectangle

/-! Convex truncations for testing a distributional Laplacian up to the boundary.
For a positive defining function g, truncation near zero produces a compact
test with a nonnegative second derivative term supported in a shrinking collar. -/
open Complex MeasureTheory InnerProductSpace Metric Filter Set
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace DiskDet.DiameterGreen
open Sobolev
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000


def gate (n : ℕ) (u : ℝ) := Real.smoothTransition (n*u-1)
def cut (n : ℕ) (s : ℝ) := ∫ u in (0:ℝ)..s, gate n u

theorem gate_smooth (n : ℕ) : ContDiff ℝ ∞ (gate n) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem gate_range (n : ℕ) (u : ℝ) : gate n u ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem gate_nonneg (n : ℕ) (x : ℝ) : 0 ≤ deriv (gate n) x := by
  have hm : Monotone (gate n) := fun _ _ h =>
    Real.smoothTransition.monotone (sub_le_sub (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)) le_rfl)
  exact hm.deriv_nonneg

theorem gate_one {n : ℕ} {x : ℝ} (h : 2 < n*x) : gate n x = 1 ∧ deriv (gate n) x = 0 := by
  have he : gate n =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
    filter_upwards [(continuous_const.mul continuous_id' : Continuous (fun y : ℝ => (n:ℝ)*y)).continuousAt
      (lt_mem_nhds h)] with y hy
    exact Real.smoothTransition.one_of_one_le (by change 2 < n*y at hy;linarith)
  exact ⟨he.eq_of_nhds,by rw [he.deriv_eq];simp⟩

theorem gate_eventually {x : ℝ} (hx : 0 < x) :
    ∀ᶠ n : ℕ in atTop, gate n x = 1 ∧ deriv (gate n) x = 0 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2 / x))] with n hn
  exact gate_one ((div_lt_iff₀ hx).mp hn)

theorem cut_zero {n : ℕ} {x : ℝ} (hx : n*x ≤ 1) : cut n x = 0 := by
  have he : EqOn (gate n) (fun _ => (0:ℝ)) (uIcc 0 x) := by
    intro y hy
    apply Real.smoothTransition.zero_iff_nonpos.mpr
    have hu : y ≤ max 0 x := hy.2
    rcases le_max_iff.mp hu with h|h
    · exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) h).trans zero_le_one)
    · exact sub_nonpos.mpr ((mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)).trans hx)
  rw [cut,intervalIntegral.integral_congr he,intervalIntegral.integral_zero]

theorem cut_deriv (n : ℕ) (x : ℝ) : HasDerivAt (cut n) (gate n x) x := by
  have hc := (gate_smooth n).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem cut_smooth (n : ℕ) : ContDiff ℝ ∞ (cut n) := by
  rw [contDiff_infty_iff_deriv,show deriv (cut n) = gate n from funext fun x => (cut_deriv n x).deriv]
  exact ⟨fun x => (cut_deriv n x).differentiableAt,gate_smooth n⟩

variable {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hD : ∀ z, 0 < g z ↔ z ∈ D)

def compactTest (hg : ContDiff ℝ ∞ g) (hD : ∀ z, 0 < g z ↔ z ∈ D) (n : ℕ) : Test := by
  refine ⟨cut n ∘ g, (cut_smooth n).comp hg, ?_⟩
  apply Set.Subset.trans (closure_minimal ?_ (isClosed_le (continuous_const (y := (1:ℝ)))
    (continuous_const.mul hg.continuous : Continuous (fun z => (n:ℝ)*g z))))
  · intro z hz
    apply (hD z).mp
    by_contra! hn
    exact (not_le.mpr zero_lt_one) (hz.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hn))
  · intro z hz
    exact le_of_not_ge fun h => hz (cut_zero h)

def defect (g : ℂ → ℝ) (n : ℕ) (z : ℂ) :=
  deriv (gate n) (g z) * ((d 1 g z)^2 + (d I g z)^2)

theorem defect_pos (n : ℕ) (z : ℂ) : 0 ≤ defect g n z :=
  mul_nonneg (gate_nonneg _ _) (by positivity)

include hg
theorem cut_grad (n : ℕ) (z : ℂ) :
    gradient (cut n ∘ g) z = gate n (g z) • gradient g z := by
  unfold gradient
  rw [((cut_deriv n _).comp_hasFDerivAt z
    ((hg.differentiable (by simp) z).hasFDerivAt)).fderiv,map_smulₛₗ]
  simp

theorem cut_lap (n : ℕ) (z : ℂ) :
    Δ (cut n ∘ g) z = gate n (g z) * Δ g z + defect g n z := by
  have ha : ContDiff ℝ 2 g := hg.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have hb : ContDiff ℝ 2 (cut n ∘ g) := ((cut_smooth n).comp hg).of_le
    (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have de (v : ℂ) : d v (cut n ∘ g) = fun x => gate n (g x) * d v g x := by
    funext x
    rw [d,((cut_deriv n _).comp_hasFDerivAt x
      ((hg.differentiable (by simp) x).hasFDerivAt)).fderiv]
    rfl
  have second (v : ℂ) : d v (d v (cut n ∘ g)) z =
      deriv (gate n) (g z) * (d v g z)^2 + gate n (g z) * d v (d v g) z := by
    have hd := (((gate_smooth n).differentiable (by simp) (g z)).hasDerivAt.comp_hasFDerivAt z
      ((hg.differentiable (by simp) z).hasFDerivAt))
    have ht : DifferentiableAt ℝ (d v g) z :=
      ((ha.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable (by norm_num) z
    rw [de]
    change fderiv ℝ (fun x => (gate n ∘ g) x * d v g x) z v = _
    rw [(hd.fun_mul ht.hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul,Function.comp_apply,d]
    ring
  have L {u : ℂ → ℝ} (h : ContDiff ℝ 2 u) :
      Δ u z = d 1 (d 1 u) z + d I (d I u) z := by
    have H (v : ℂ) : d v (d v u) z = fderiv ℝ (fderiv ℝ u) z v v := by
      unfold d
      rw [fderiv_clm_apply ((h.fderiv_right (m := 1) (by norm_num)).differentiable
        (by norm_num) z) (differentiableAt_const (c := v))]
      simp
    simp [H, laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply]
  rw [L hb,L ha,second,second,defect]
  ring

end DiskDet.DiameterGreen
