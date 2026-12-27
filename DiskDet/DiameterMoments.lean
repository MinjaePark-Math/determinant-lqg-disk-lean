import DiskDet.DiameterExtend
import DiskDet.MomentDense

/-! Polynomial tests on the disk. The positive defining functions in
DiameterExtend permit both components of (1 - |z|²) z^a conjugate(z)^b. -/
open Complex MeasureTheory InnerProductSpace Metric Filter Set
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace DiskDet.DiameterGreen
open Sobolev
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000


open scoped ComplexConjugate

def mon (a b : ℕ) (z : ℂ) := z^a * conj z ^ b

theorem mon_smooth (a b : ℕ) : ContDiff ℝ ∞ (mon a b) :=
  (contDiff_id.pow a).mul (conjCLE.contDiff.pow b)

def part (v : ℂ) (f : ℂ → ℂ) (z : ℂ) := fderiv ℝ f z v

theorem mon_part (a b : ℕ) (v : ℂ) :
    part v (mon a b) = fun z => ((a:ℂ) * v) * mon (a-1) b z +
      ((b:ℂ) * conj v) * mon a (b-1) z := by
  funext z
  have hh := (hasFDerivAt_pow (𝕜 := ℝ) (x := z) a).mul
    ((conjCLE.hasFDerivAt (x := z)).pow b)
  change fderiv ℝ ((fun x : ℂ => x ^ a) * (fun x => conjCLE x ^ b)) z v = _
  rw [hh.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
    smul_eq_mul, nsmul_eq_mul, mon]
  ring

theorem lap_parts {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    Δ f z = part 1 (part 1 f) z + part I (part I f) z := by
  have h (v : ℂ) : part v (part v f) z = fderiv ℝ (fderiv ℝ f) z v v := by
    unfold part
    rw [fderiv_clm_apply ((hf.fderiv_right (m := ∞) (by simp)).differentiable
      (by simp) z) (differentiableAt_const (c := v))]
    simp
  simp [h, laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_two_apply]

theorem mon_second (a b : ℕ) (v z : ℂ) :
    part v (part v (mon a b)) z =
      ((a:ℂ)*v) * part v (mon (a-1) b) z +
      ((b:ℂ)*conj v) * part v (mon a (b-1)) z := by
  have h i j := ((mon_smooth i j).differentiable (by simp) z).hasFDerivAt
  have he := ((h (a-1) b).const_mul ((a:ℂ)*v)).fun_add
    ((h a (b-1)).const_mul ((b:ℂ)*conj v))
  rw [mon_part]
  unfold part
  rw [he.fderiv]
  rfl

theorem mon_lap (a b : ℕ) (z : ℂ) :
    Δ (mon a b) z = (4*(a:ℂ)*b) * mon (a-1) (b-1) z := by
  rw [lap_parts (mon_smooth a b),mon_second,mon_second]
  simp only [mon_part,conj_I,map_one]
  linear_combination ((a:ℂ)*((a-1:ℕ):ℂ)*mon (a-1-1) b z +
    (b:ℂ)*((b-1:ℕ):ℂ)*mon a (b-1-1) z -
    2 * (a:ℂ)*b*mon (a-1) (b-1) z) * I_sq

def bubble (a b : ℕ) (z : ℂ) := (gap z : ℂ) * mon a b z

theorem bubble_smooth (a b : ℕ) : ContDiff ℝ ∞ (bubble a b) :=
  (ofRealCLM.contDiff.comp gap_smooth).mul (mon_smooth a b)

theorem bubble_lap (a b : ℕ) (z : ℂ) :
    Δ (bubble a b) z = (4*(a:ℂ)*b) * mon (a-1) (b-1) z -
      (4*((a:ℂ)+1)*((b:ℂ)+1)) * mon a b z := by
  have he : mon a b = bubble a b + mon (a+1) (b+1) := by
    funext x
    have hm : x * conj x = (↑(‖x‖^2) : ℂ) := by
      rw [RCLike.mul_conj]
      simp
    simp only [Pi.add_apply,bubble,gap,ofReal_sub,ofReal_one,mon,pow_succ x a,pow_succ (conj x) b]
    rw [← hm]
    ring
  have h := ((twice (bubble_smooth a b)).contDiffAt (x := z) |>.laplacian_add_nhds
    (twice (mon_smooth (a+1) (b+1))).contDiffAt).eq_of_nhds
  rw [← he,Pi.add_apply,mon_lap,mon_lap] at h
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at h
  exact eq_sub_of_add_eq h.symm

end DiskDet.DiameterGreen
