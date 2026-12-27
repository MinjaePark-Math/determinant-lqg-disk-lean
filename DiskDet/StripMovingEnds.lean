import DiskDet.StripMovingChart

/-! The horizontal coordinate and the logarithmic Jacobian up to both regular boundary arcs. -/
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

open FullField

namespace Reconstruct

namespace Moving

open HarmonicMass
local notation "Pstd" => Loops.coordinateLaw 1
variable (c : Sobolev.Chart)

open scoped ComplexConjugate

theorem real_pole (b : ℝ) : conj (dilation b).a = (dilation b).a := by
  change conj ((apex 0 (exp b) - Complex.I) / conj (apex 0 (exp b) + Complex.I)) = _
  change _ = (apex 0 (exp b) - Complex.I) / conj (apex 0 (exp b) + Complex.I)
  rw [map_div₀,starRingEnd_self_apply]
  have h : conj (apex 0 (exp b) - Complex.I) = -(apex 0 (exp b) - Complex.I) := by
    simp [apex,-Complex.ofReal_exp]
    ring
  have k : conj (apex 0 (exp b) + Complex.I) = -(apex 0 (exp b) + Complex.I) := by
    simp [apex,-Complex.ofReal_exp]
    ring
  rw [h,k,neg_div,div_neg]

theorem fixes (t : Triple) (b : ℝ) (z : ℂ) (hz : z = 1 ∨ z = -1) :
    normalize t (image t b) z = z := by
  have hu : ‖z‖ ≤ 1 := by rcases hz with rfl|rfl <;> simp
  have hd := (dilation b).denom hu
  rw [image_eq t b hu,Sobolev.Chart.act,HarmonicKernel.automorphism,unit_rotation,
    one_mul,div_eq_iff hd,real_pole]
  rcases hz with rfl|rfl <;> ring

theorem anchor_clock (t : Triple) (b : ℝ) : time (normalize t (image t b) 0) = b := by
  have h₀ : (0:ℂ) ∈ Sobolev.D := by simp [Sobolev.D]
  have ha : Semicircle.chart Complex.I = 0 := by simp [Semicircle.chart]
  have hi : 0 < Complex.I.im := by simp
  have hp : 0 < (Semicircle.loc 0 (exp b) Complex.I).im := by
    rw [loc_im]; exact mul_pos (exp_pos _) hi
  have hc := cayley_clock ⟨_,auto_map t (image t b) h₀⟩
  change log ‖CayleyKernel.f (normalize t (image t b) 0)‖ = _ at hc
  rw [← hc,image_eq t b (mem_ball_zero_iff.mp h₀).le,← ha,dilation,zoom_action 0 _ hi,
    Semicircle.window,inverse_chart hp.le]
  simp only [Semicircle.loc,Complex.ofReal_zero,zero_add,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),log_exp]

theorem chords (t : Triple) (b : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hp : 1 + z ≠ 0) (hm : 1 - z ≠ 0) :
    time (normalize t (image t b) z) = time z +
        (logTerm t (image t b) (-1) - logTerm t (image t b) 1)/2 ∧
      Radius.jac (normalize t (image t b) z) + logTerm t (image t b) z = Radius.jac z := by
  have h₁ : (-1:ℂ) ≠ z := by intro h; apply hp; rw [← h,add_neg_cancel]
  have he := Palm.log_chord t (image t b) (by simp : ‖(-1:ℂ)‖ ≤ 1) hz h₁
  have hf := Palm.log_chord t (image t b) (by simp : ‖(1:ℂ)‖ ≤ 1) hz (sub_ne_zero.mp hm)
  have hg := Palm.log_chord t (image t b) (by simp : ‖(-1:ℂ)‖ ≤ 1)
    (by simp : ‖(1:ℂ)‖ ≤ 1) (by norm_num)
  have hw (x : ℂ) : ‖-1 - x‖ = ‖1 + x‖ := by rw [sub_eq_add_neg,← neg_add,norm_neg]
  rw [fixes t b _ (Or.inr rfl),hw,hw] at he
  rw [fixes t b _ (Or.inl rfl)] at hf
  rw [fixes t b _ (Or.inr rfl),fixes t b _ (Or.inl rfl)] at hg
  unfold time Radius.jac
  constructor <;> linarith

theorem translate_clock (t : Triple) (b : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hp : 1 + z ≠ 0) (hm : 1 - z ≠ 0) :
    time (normalize t (image t b) z) = b + time z := by
  have h := (chords t b (by simp : ‖(0:ℂ)‖ ≤ 1) (by simp) (by simp)).1
  rw [anchor_clock,show time 0 = 0 by simp [time],zero_add] at h
  rw [(chords t b hz hp hm).1,← h,add_comm]

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
