import DiskDet.StripProbeAlgebra

/-! The product algebra separates even nonpositive paths and determines their probability law. -/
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

theorem char_single (s : ℝ) (f : space) :
    character (Finsupp.single s 1) f = exp (-(f.val s)^2) := by
  change (Finsupp.single s 1 : Key).prod (fun t n => basis t n f) = _
  rw [Finsupp.prod_single_index (basis_one s f)]
  simp [basis]

theorem valid_single {s : ℝ} (hs : 0 < s) : valid (Finsupp.single s 1) := by
  intro r hr
  exact Finsupp.single_eq_of_ne (hr.trans_lt hs).ne

theorem ident {f g : space} (h : ∀ k, valid k → character k f = character k g) : f = g := by
  have he (s : ℝ) (hs : 0 < s) : f.val s = g.val s := by
    have hh := h _ (valid_single hs)
    rw [char_single,char_single] at hh
    have hh := neg_injective (Real.exp_injective hh)
    have hx := congrArg Real.sqrt hh
    rwa [sqrt_sq_eq_abs,sqrt_sq_eq_abs,abs_of_nonpos (f.property.1 _),
      abs_of_nonpos (g.property.1 _),neg_inj] at hx
  apply Subtype.ext
  apply ContinuousMap.ext
  intro s
  rcases lt_trichotomy s 0 with hs|hs|hs
  · rw [← f.property.2.1 s,← g.property.2.1 s]
    exact he _ (neg_pos.mpr hs)
  · rw [hs,f.property.2.2,g.property.2.2]
  exact he s hs

theorem separates : (algebra.map (BoundedContinuousFunction.toContinuousMapStarₐ ℝ)).SeparatesPoints := by
  intro f g h
  by_contra! he
  apply h
  apply ident
  intro k hk
  exact he _ ⟨_,⟨_,char_mem hk,rfl⟩,rfl⟩

theorem determine {μ ν : Measure space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ k, valid k → (∫ f, character k f ∂μ) = ∫ f, character k f ∂ν) : μ = ν := by
  apply ext_of_forall_mem_subalgebra_integral_eq_of_polish separates
  intro F hF
  change F ∈ (Algebra.adjoin ℝ (family : Set (space →ᵇ ℝ))).toSubmodule at hF
  rw [Algebra.adjoin_eq_span,family.closure_eq] at hF
  induction hF using Submodule.span_induction with
  | mem f hf => obtain ⟨k,hk,rfl⟩ := hf; exact h k hk
  | zero => simp
  | add f g _ _ hf hg =>
    simp only [BoundedContinuousFunction.add_apply,integral_add (f.integrable _) (g.integrable _),
      hf,hg]
  | smul c f _ hf =>
    simp only [BoundedContinuousFunction.smul_apply,smul_eq_mul,integral_const_mul,hf]

end Shape

end Moments

end Transfer

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
