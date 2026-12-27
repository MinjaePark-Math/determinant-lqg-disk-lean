import DiskDet.StripMovingMeasure

/-! Joint equivariance for the full lateral reconstruction, at any positive subcritical charge. -/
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

theorem height_change (t : Triple) (a b : ℝ) (g : Motion) :
    Reconstruct.height a (along b g) =
      pull (image t b) t (Reconstruct.height a g) +
        boundaryCharge a • localCode (logField t (image t b)) := by
  apply dual_ext
  intro f
  have hc : ContinuousOn (fun z => along b g (time z) + boundaryCharge a * Radius.jac z)
      Sobolev.D := continuousOn_iff_continuous_restrict.mpr
        (((along b g).continuous.comp clock_cont).add (continuous_const.mul jac_cont))
  have hi := Sobolev.Chart.test_integrable hc f
  have hl : ContinuousOn (logTerm t (image t b)) Sobolev.D :=
    (log_extension _ _).choose.continuous.continuousOn.congr
      (log_extension t (image t b)).choose_spec.symm
  have hj := (Sobolev.Chart.test_integrable hl f).const_mul
    (boundaryCharge a)
  rw [map_add,← sub_eq_iff_eq_add,height_read,map_smul,smul_eq_mul,localRead_code,
    logField_read,← integral_const_mul,← integral_sub hi hj,pull_read,height_read,
    test_change _ _ _ (fun z => g (time z) + boundaryCharge a * Radius.jac z)]
  apply setIntegral_congr_fun measurableSet_ball
  intro z hz
  have hp := Radius.num ⟨z,hz⟩
  have hm := Radius.den ⟨z,hz⟩
  have h := mem_ball_zero_iff.mp hz
  dsimp only
  rw [translate_clock _ _ h.le hp hm,← (chords t b h.le hp hm).2,
    show along b g (time z) = g (b + time z) by
      change g (time z + b) = _
      rw [add_comm]]
  ring

abbrev Uncut := LocalDual × Measure B

def actOn (a : ℝ) (t p : Triple) (x : Uncut) : Uncut :=
  (pull p t x.1 + boundaryCharge a • localCode (logField t p),
    x.2.map (TripleAction.circle p t))

theorem actOn_meas (a : ℝ) (t p : Triple) : Measurable (actOn a t p) :=
  (((pull p t).continuous.measurable.comp measurable_fst).add measurable_const).prodMk
    ((Measure.measurable_map _ (continuous_circle p t).measurable).comp measurable_snd)

theorem joint (ha : a ∈ Ioo (0:ℝ) 2) (t : Triple) (b : ℝ) :
    ∀ᵐ ω ∂freeSource, ∀ g : Motion,
    pair a (Reconstruct.lateral A ha (move A (dilation b) ω),along b g) =
      actOn a t (image t b) (pair a (Reconstruct.lateral A ha ω,g)) := by
  filter_upwards [lateral A t b,measure_move A ha t b] with ω h₁ h₂ g
  refine Prod.ext ?_ (h₂ g)
  change (projection A).Y (move A (dilation b) ω) + Reconstruct.height a (along b g) =
    pull (image t b) t ((projection A).Y ω + Reconstruct.height a g) +
      boundaryCharge a • localCode (logField t (image t b))
  rw [h₁,height_change t,map_add,add_assoc]

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
