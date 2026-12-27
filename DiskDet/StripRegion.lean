import DiskDet.StripLineChart

/-! Dilation transports each sign of strip time separately, up to null endpoints. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Strip
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

open Sobolev ModeChange MobiusChart CriticalLocalization PerimeterDraw NearCritical
open UniformEmbedding SequenceLaw TwoCharge CriticalLength
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open scoped BoundedContinuousFunction
namespace Radius
variable {W : Type*} [MeasurableSpace W]

namespace Fixed
open Semicircle Real DiameterGreen DiameterGreen.Grid DiameterGreen.Sampling
variable (A : SmoothBasis) {a b r s : ℝ}
local notation "B" => BoundaryPoint
local notation "Ω" => FreeSample

theorem line_regular : ∀ᵐ x : ℝ ∂volume, x ≠ 0 ∧ log |x| ≠ 0 := by
  have hf : Set.Finite ({0,1,-1} : Set ℝ) := by simp
  apply ae_iff.mpr
  apply measure_mono_null _ (hf.measure_zero volume)
  intro x h
  by_cases hx : x = 0
  · simp [hx]
  have he : log |x| = 0 := by
    by_contra hn
    exact h ⟨hx,hn⟩
  have hu := exp_log (abs_pos.mpr hx)
  rw [he,exp_zero] at hu
  rcases le_total 0 x with hp|hp
  · rw [abs_of_nonneg hp] at hu
    simp [hu]
  rw [abs_of_nonpos hp] at hu
  rw [show x = -1 by linarith]
  simp

theorem side_line (k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    side k (atLine x) ↔ (k:ℝ) ≤ |log (|x|)| ∧ |log (|x|)| < (k:ℝ)+1 := by
  obtain ⟨⟨h₁,h₂⟩,ht,_⟩ := atLine_eval hx
  rw [side,ht]
  exact ⟨fun h => h.2.2,fun h => ⟨h₁,h₂,h⟩⟩

theorem shift_region (k : ℕ) {E : Set B} (he : E = right ∨ E = rightᶜ) :
    ∃ d : ℝ, ∀ᵐ x : ℝ ∂volume, exp d * x ∈ region k E ↔ x ∈ region 0 E := by
  have ht (d : ℝ) {x : ℝ} (hx : x ≠ 0) : log |exp d*x| = d + log |x| := by
    rw [abs_mul,abs_of_pos (exp_pos _),log_mul (exp_pos _).ne' (abs_ne_zero.mpr hx),log_exp]
  rcases he with rfl|rfl
  · refine ⟨k,?_⟩
    filter_upwards [line_regular] with x hx
    have hb := mul_ne_zero (exp_pos (k:ℝ)).ne' hx.1
    simp only [region,right,mem_setOf_eq,side_line k hb,side_line 0 hx.1,
      (atLine_eval hb).2.1,(atLine_eval hx.1).2.1,ht _ hx.1,Nat.cast_zero]
    constructor
    · rintro ⟨⟨hl,hu⟩,hp⟩
      rw [abs_of_nonneg hp] at hl hu
      rw [abs_of_nonneg (show 0 ≤ log |x| by linarith)]
      exact ⟨⟨by linarith,by linarith⟩,by linarith⟩
    rintro ⟨⟨_,hu⟩,hp⟩
    rw [abs_of_nonneg hp] at hu
    rw [abs_of_nonneg (add_nonneg (Nat.cast_nonneg k) hp)]
    exact ⟨⟨by linarith,by linarith⟩,by positivity⟩
  · refine ⟨-(k:ℝ),?_⟩
    filter_upwards [line_regular] with x hx
    have hb := mul_ne_zero (exp_pos (-(k:ℝ))).ne' hx.1
    simp only [region,right,mem_setOf_eq,mem_compl_iff,side_line k hb,side_line 0 hx.1,
      (atLine_eval hb).2.1,(atLine_eval hx.1).2.1,ht _ hx.1,Nat.cast_zero,not_le]
    constructor
    · rintro ⟨⟨hl,hu⟩,hp⟩
      rw [abs_of_neg hp] at hl hu
      have hn := lt_of_le_of_ne (show log |x| ≤ 0 by linarith) hx.2
      rw [abs_of_neg hn]
      exact ⟨⟨by linarith,by linarith⟩,hn⟩
    rintro ⟨⟨_,hu⟩,hp⟩
    rw [abs_of_neg hp] at hu
    have hn : -(k:ℝ) + log |x| < 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [abs_of_neg hn]
    exact ⟨⟨by linarith,by linarith⟩,hn⟩

end Fixed
end Radius
end DiskDet.TripleAction.Strip
