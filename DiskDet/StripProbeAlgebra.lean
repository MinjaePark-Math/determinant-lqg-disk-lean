import DiskDet.StripRadialSupport

/-! The algebra of products of one-time probes on the common path space. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace DiskDet.DiameterGreen.Grid
open Sobolev Semicircle TripleAction.Strip.Radius TripleAction.Strip.Radius.Fixed
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
variable (A : SmoothBasis)


local notation "Ω" => FreeSample
variable {a r : ℝ}

namespace Contest
variable {H : ℝ → ℝ} {i j : ℤ} {n : ℕ} {T R : ℝ}


open Direction

namespace Crossing
variable {f : Motion} {d x t : ℝ} {k l : ℕ}

namespace Transfer
variable {b c u v : ℝ}

namespace Moments
variable {S : Finset ℝ} {p : ℝ → ℝ}

namespace Shape
open scoped BoundedContinuousFunction

abbrev Key := ℝ →₀ ℕ

def valid (k : Key) := ∀ s, s ≤ 0 → k s = 0

def basis (s : ℝ) (n : ℕ) (f : space) := exp (-(n:ℝ) * (f.val s)^2)

theorem basis_one (s : ℝ) (f : space) : basis s 0 f = 1 := by simp [basis]

theorem basis_add (s : ℝ) (m n : ℕ) (f : space) :
    basis s (m+n) f = basis s m f * basis s n f := by
  rw [basis,basis,basis,← exp_add,Nat.cast_add]
  congr 1
  ring

theorem basis_bound (s : ℝ) (n : ℕ) (f : space) : basis s n f ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by simp) (sq_nonneg _))

def character (k : Key) : space →ᵇ ℝ where
  toFun f := k.prod (fun s n => basis s n f)
  continuous_toFun := by
    apply continuous_finset_prod
    intro s _
    have hc : Continuous (fun f : space => f.val s) :=
      (continuous_eval_const s).comp continuous_subtype_val
    exact (continuous_const.mul (hc.pow 2)).rexp
  map_bounded' := by
    have hb (f : space) : |k.prod (fun s n => basis s n f)| ≤ 1 := by
      rw [Finsupp.prod,abs_of_nonneg (Finset.prod_nonneg
        (fun i _ => show 0 ≤ basis i (k i) f from (exp_pos _).le))]
      exact Finset.prod_le_one (fun i _ => (exp_pos _).le) (fun i _ => basis_bound _ _ _)
    refine ⟨2,fun f g => ?_⟩
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (by linarith [hb f,hb g])

def family : Submonoid (space →ᵇ ℝ) where
  carrier := {F | ∃ k, valid k ∧ F = character k}
  one_mem' := by
    refine ⟨0,fun _ _ => rfl,?_⟩
    ext f
    change (1:ℝ) = (0 : Key).prod (fun s n => basis s n f)
    simp
  mul_mem' := by
    rintro _ _ ⟨k,hk,rfl⟩ ⟨l,hl,rfl⟩
    refine ⟨k+l,fun s hs => by simp [hk s hs,hl s hs],?_⟩
    ext f
    change k.prod (fun s n => basis s n f) * l.prod (fun s n => basis s n f) =
      (k+l).prod (fun s n => basis s n f)
    exact (Finsupp.prod_add_index' (fun s => basis_one s f)
      (fun s i j => basis_add s i j f)).symm

def algebra : StarSubalgebra ℝ (space →ᵇ ℝ) where
  toSubalgebra := Algebra.adjoin ℝ (family : Set (space →ᵇ ℝ))
  star_mem' := by
    intro f hf
    have he : star f = f := by ext; simp
    rwa [he]

theorem char_mem {k : Key} (hk : valid k) : character k ∈ algebra :=
  Algebra.subset_adjoin (show character k ∈ family from ⟨k,hk,rfl⟩)

end Shape

end Moments

end Transfer

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
