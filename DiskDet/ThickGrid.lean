import DiskDet.FrostmanDiameter

/-! # A finite net of the circle at the correlation scale -/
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

namespace Thick

def spacing (k : ℕ) := delta k / 8
def count (k : ℕ) := ⌊2 * Real.pi / spacing k⌋₊ + 1
def center (k : ℕ) (i : Fin (count k)) : Boundary :=
  let t : ℝ := i.val * spacing k - Real.pi
  ⟨Complex.exp (t * Complex.I),Complex.norm_exp_ofReal_mul_I t⟩

def cell (k : ℕ) (z : Boundary) := ball z (delta k / 2)

theorem cell_diam (k : ℕ) (z : Boundary) :
    EMetric.diam (cell k z) ≤ ENNReal.ofReal (delta k) := by
  apply EMetric.diam_le
  intro v hv u hu
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  have h : dist v z < delta k / 2 := hv
  have h' : dist u z < delta k / 2 := hu
  linarith [dist_triangle_right v u z]

theorem cover (k : ℕ) (z : Boundary) :
    ∃ i : Fin (count k), z ∈ cell k (center k i) := by
  let θ := z.val.arg
  let v := (θ + Real.pi) / spacing k
  have hs : 0 < spacing k := by unfold spacing; have := delta_pos k; positivity
  have hθ : -Real.pi ≤ θ ∧ θ ≤ Real.pi := abs_le.mp (Complex.abs_arg_le_pi z.val)
  have hv : 0 ≤ v := div_nonneg (by linarith) hs.le
  have hn : ⌊v⌋₊ < count k := Nat.lt_succ_of_le
    (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hs.le))
  let i : Fin (count k) := ⟨⌊v⌋₊,hn⟩
  let t : ℝ := i.val * spacing k - Real.pi
  have he : θ - t < spacing k := by
    have h : θ + Real.pi < (⌊v⌋₊ + 1 : ℝ) * spacing k :=
      (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one v)
    change θ - (⌊v⌋₊ * spacing k - Real.pi) < spacing k
    linarith
  have ht : 0 ≤ θ - t := by
    have h : (⌊v⌋₊ : ℝ) * spacing k ≤ θ + Real.pi :=
      (le_div_iff₀ hs).mp (Nat.floor_le hv)
    change 0 ≤ θ - (⌊v⌋₊ * spacing k - Real.pi)
    linarith
  refine ⟨i,?_⟩
  change dist z (center k i) < _
  rw [Subtype.dist_eq,dist_eq_norm]
  let u := (↑(θ-t) : ℂ) * Complex.I
  have hu : ‖u‖ = θ - t := by
    unfold u
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
  have hid : z.val - (center k i).val =
      (Complex.exp u - 1) * Complex.exp (t * Complex.I) := by
    rw [sub_mul,← Complex.exp_add,one_mul]
    have hv' : u + t * Complex.I = θ * Complex.I := by unfold u; push_cast; ring
    rw [hv']
    have hz := Complex.norm_mul_exp_arg_mul_I z.val
    rw [z.property,Complex.ofReal_one,one_mul] at hz
    exact congrArg (fun w => w - (center k i).val) hz.symm
  rw [hid,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
  unfold spacing at he
  apply (Complex.norm_exp_sub_one_le (x := u) (by linarith [delta_lt k])).trans_lt
  linarith [delta_pos k]

def netConst := 16 * Real.pi + 1

theorem size (k : ℕ) : (count k : ℝ≥0∞) ≤
    ENNReal.ofReal netConst * ENNReal.ofReal (Real.exp (scale k)) := by
  have hp := delta_pos k
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by unfold netConst; positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h := Nat.floor_le (show 0 ≤ 2 * Real.pi / spacing k by unfold spacing; positivity)
  have hu : 2 * Real.pi / spacing k = 16 * Real.pi * Real.exp (scale k) := by
    unfold spacing delta
    rw [Real.exp_neg]
    field_simp
    ring
  unfold count netConst
  rw [hu] at h ⊢
  push_cast
  nlinarith [Real.add_one_le_exp (scale k),scale_pos k]

end Thick

end Barrier

end Chart
end DiskDet.Sobolev

