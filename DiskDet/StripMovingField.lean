import DiskDet.StripMovingEnds

/-! Jointly moving the pin and the continuous vertical path gives exact lateral pullback. -/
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

theorem pin (t : Triple) (b : ℝ) : ∀ᵐ ω ∂freeSource,
    pull (image t b) t (localCode (Upper.pinField A ω)) =
      localCode (Upper.pinField A (move A (dilation b) ω)) + path A ω b • localCode oneImage := by
  filter_upwards [move_ae A (dilation b),anchor A b] with ω h e
  have hh : freeHarmonic (move A (dilation b) ω) =
      (dilation b).dual (freeHarmonic ω) - (dilation b).scalar ω.2 • oneImage := h.2
  rw [Upper.pinField,Upper.pinField,Semicircle.diskSample,Semicircle.diskSample,
    h.1,hh,e,map_add,map_smul,map_add,map_smul,pull_one,dual_eq]
  simp only [map_add,map_sub,map_smul,map_neg,neg_smul,sub_smul,add_smul]
  module

theorem lateral (t : Triple) (b : ℝ) : ∀ᵐ ω ∂freeSource,
    (projection A).Y (move A (dilation b) ω) = pull (image t b) t ((projection A).Y ω) := by
  filter_upwards [pin A t b,all_times A b] with ω hp he
  apply dual_ext
  intro f
  have hk := congrArg (localRead f) hp
  rw [pull_read,localRead_code,map_add,localRead_code,map_smul,smul_eq_mul,
    localRead_code,oneImage,read_plane] at hk
  rw [pull_read,Projection.Y_read,Projection.Y_read]
  simp only [Grid.projection]
  rw [hk,test_change _ _ _ (fun z => path A ω (time z))]
  change readTest f (Upper.pinField A (move A (dilation b) ω)) -
    (∫ z in Sobolev.D, path A (move A (dilation b) ω) (time z) * f.val z) =
      readTest f (Upper.pinField A (move A (dilation b) ω)) +
        path A ω b * (∫ z in Sobolev.D, 1 * f.val z) -
          ∫ z in Sobolev.D, path A ω (time (normalize t (image t b) z)) * f.val z
  have hi := Direction.trace_integrable (path A (move A (dilation b) ω)) f
  have hj := (Sobolev.Chart.test_integrable (continuousOn_const (c := (1:ℝ))) f).const_mul
    (path A ω b)
  rw [← integral_const_mul,show ∀ X Y Z W : ℝ, X - Y = X + Z - W ↔ W = Z + Y by intros; constructor <;> intro h <;> linarith,
    ← integral_add hj hi]
  apply setIntegral_congr_fun measurableSet_ball
  intro z hz
  dsimp only
  rw [translate_clock t b (mem_ball_zero_iff.mp hz).le (Radius.num ⟨z,hz⟩)
      (Radius.den ⟨z,hz⟩),he]
  ring

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
