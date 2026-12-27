import DiskDet.StripMeshControl

/-! A summable uniform estimate for the grid approximations to the radial process. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology NNReal
noncomputable section
namespace DiskDet.DiameterGreen
open Sobolev Semicircle
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

open scoped ENNReal
namespace Grid
variable (A : SmoothBasis)

variable {A} {x : FreeSample} {m n : ℕ} {t s : ℝ}

def index (n : ℕ) (t : ℝ) := ⌊t * 16^n⌋
def snap (n : ℕ) (t : ℝ) := tm n (index n t)
def sample (A : SmoothBasis) (x : FreeSample) (n : ℕ) (t : ℝ) := radial A (snap n t) x

def Fine (A : SmoothBasis) (x : FreeSample) (m n : ℕ) := ∀ i ≤ 16, x ∉ bad A m i n
def GoodPath (A : SmoothBasis) (x : FreeSample) := ∀ m, ∀ᶠ n in atTop, Fine A x m n

theorem good_path (A : SmoothBasis) : ∀ᵐ x ∂freeSource, GoodPath A x :=
  ae_all_iff.mpr (eventually_good A)

theorem Fine.bound (h : Fine A x m n) {j k : ℤ} (hj : j ∈ indices m n)
    (hl : j ≤ k) (hu : k ≤ j + 16) :
    dist (radial A (tm n k) x) (radial A (tm n j) x) ≤ step n := by
  let i := (k-j).toNat
  have hi : i ≤ 16 := by unfold i; omega
  have he : k = j + i := by unfold i; omega
  by_contra! hd
  rw [he] at hd
  exact h i hi (mem_iUnion₂.mpr ⟨j,hj,hd.le⟩)

theorem index_mem (n : ℕ) (ht : |t| ≤ m) : index n t ∈ indices m n := by
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  apply Finset.mem_Icc.mpr
  constructor
  · apply Int.le_floor.mpr
    push_cast
    exact mul_le_mul_of_nonneg_right hl (by positivity)
  · exact Int.cast_le (R := ℝ) |>.mp (by
      push_cast
      exact (Int.floor_le _).trans (mul_le_mul_of_nonneg_right hu (by positivity)))

theorem Fine.jump (h : Fine A x m (n+1)) (ht : |t| ≤ m) :
    dist (sample A x (n+1) t) (sample A x n t) ≤ step (n+1) := by
  let j := index n t
  have hj : j * 16 ∈ indices m (n+1) := by
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp (index_mem n ht)
    rw [indices,Finset.mem_Icc,pow_succ,← mul_assoc,← mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_right hl (by norm_num),mul_le_mul_of_nonneg_right hu (by norm_num)⟩
  have he : snap n t = tm (n+1) (j*16) := by
    rw [snap,tm,tm,Int.cast_mul,Int.cast_ofNat,pow_succ]
    unfold j
    field_simp
  unfold sample
  rw [he]
  apply h.bound hj
  · apply Int.le_floor.mpr
    rw [Int.cast_mul,Int.cast_ofNat,pow_succ,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Int.floor_le _) (by norm_num)
  · apply Int.cast_le (R := ℝ) |>.mp
    refine (Int.floor_le _).trans ?_
    push_cast
    rw [pow_succ]
    unfold j index
    linarith [Int.lt_floor_add_one (t * 16^n)]

theorem Fine.close (h : Fine A x m n) (ht : |t| ≤ m) (hs : |s| ≤ m)
    (hd : dist t s < 1/16^n) : dist (sample A x n t) (sample A x n s) ≤ step n := by
  rw [Real.dist_eq,lt_div_iff₀ (by positivity),← abs_of_nonneg
    (show 0 ≤ (16:ℝ)^n by positivity),← abs_mul,abs_lt] at hd
  have hi : (index n t : ℝ) < index n s + 2 ∧ (index n s : ℝ) < index n t + 2 := by
    unfold index
    constructor <;> linarith [Int.floor_le (t * 16^n), Int.floor_le (s * 16^n),
      Int.lt_floor_add_one (t * 16^n), Int.lt_floor_add_one (s * 16^n)]
  have he : index n t < index n s + 2 ∧ index n s < index n t + 2 := by exact_mod_cast hi
  rcases le_total (index n s) (index n t) with hx|hx
  · exact h.bound (index_mem n hs) hx (by omega)
  rw [dist_comm]
  exact h.bound (index_mem n ht) hx (by omega)

end Grid
end DiskDet.DiameterGreen
