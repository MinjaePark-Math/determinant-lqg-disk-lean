import DiskDet.DiameterMoments
import DiskDet.SobolevPotential

/-! Uniqueness for the Dirichlet part of the Cayley correction. -/
open Complex MeasureTheory InnerProductSpace Metric Filter Set
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace DiskDet.DiameterGreen
open Sobolev
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000


open scoped ComplexConjugate
open Semicircle

def err (z : ℂ) : ℂ := residual z
theorem err_int : IntegrableOn err D := residual_integrable.ofReal

theorem bubble_component (a b : ℕ) (L : ℂ →L[ℝ] ℝ) :
    L (∫ z in D, err z * Δ (bubble a b) z) = 0 := by
  have hi : IntegrableOn (fun z => err z * Δ (bubble a b) z) D := by
    apply test_mul err_int
    have hd := ((bubble_smooth a b).fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)
    simp only [laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_two_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    fun_prop
  rw [← L.integral_comp_comm hi]
  refine Eq.trans ?_ (gap_test (L.contDiff.comp (mon_smooth a b)))
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  have he : (fun w => gap w * (L ∘ mon a b) w) = L ∘ bubble a b := by
    funext w
    change gap w * L (mon a b w) = L ((gap w : ℂ) * mon a b w)
    rw [← Complex.real_smul,map_smul,smul_eq_mul]
  dsimp only
  rw [he,((twice (bubble_smooth a b)).contDiffAt.laplacian_CLM_comp_left_nhds
    (x := z) (l := L)).eq_of_nhds]
  rw [err,← Complex.real_smul,map_smul,smul_eq_mul]
  rfl

theorem bubble_zero (a b : ℕ) : (∫ z in D, err z * Δ (bubble a b) z) = 0 :=
  Complex.ext (bubble_component a b reCLM) (bubble_component a b imCLM)

theorem all_moments (a b : ℕ) : (∫ z in D, err z * mon a b z) = 0 := by
  have step (i j : ℕ) : (4*(i:ℂ)*j) * (∫ z in D, err z * mon (i-1) (j-1) z) -
      (4*((i:ℂ)+1)*((j:ℂ)+1)) * (∫ z in D, err z * mon i j z) = 0 := by
    have he (z : ℂ) : err z * Δ (bubble i j) z =
        (4*(i:ℂ)*j) * (err z * mon (i-1) (j-1) z) -
        (4*((i:ℂ)+1)*((j:ℂ)+1)) * (err z * mon i j z) := by
      rw [bubble_lap]
      ring
    have hi (c : ℂ) (u v : ℕ) : IntegrableOn (fun z => c * (err z * mon u v z)) D :=
      (test_mul err_int (mon_smooth u v).continuous).const_mul c
    have h := bubble_zero i j
    simp_rw [he] at h
    rwa [integral_sub (hi _ _ _) (hi _ _ _),integral_const_mul,integral_const_mul] at h
  have hn (i j : ℕ) : (4*((i:ℂ)+1)*((j:ℂ)+1)) ≠ 0 := by
    exact_mod_cast (show (4*(i+1)*(j+1) : ℕ) ≠ 0 by positivity)
  induction a generalizing b with
  | zero =>
    have h := step 0 b
    rw [Nat.cast_zero,mul_zero,zero_mul,zero_mul,zero_sub,neg_eq_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (by simpa only [Nat.cast_zero] using hn 0 b)
  | succ a ih =>
    have h := step (a+1) b
    rw [Nat.add_sub_cancel,ih,mul_zero,zero_sub,neg_eq_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (hn _ _)

theorem potential_ae : (U : ℂ → ℝ) =ᵐ[volume] potential := by
  have h := Neumann.zero_of_integrable_moments err err_int all_moments
  have hu : U ∈ Neumann.diskOnly ℝ := by
    rw [U,← Neumann.area_bulk]
    exact Neumann.area_supported _
  filter_upwards [hu,(ae_restrict_iff' measurableSet_ball).mp h] with z hout hin
  by_cases hz : z ∈ D
  · have he : (↑(potential z - U z) : ℂ) = 0 := hin hz
    exact (sub_eq_zero.mp (ofReal_eq_zero.mp he)).symm
  exact (hout hz).trans (potential_off _ hz).symm

end DiskDet.DiameterGreen
