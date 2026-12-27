import DiskDet.StripDiskTransport
import DiskDet.SemicirclePinDefect

/-! Evaluation of an arbitrary radial covariance vector on the disk. -/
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
variable {A : SmoothBasis} {a b r s : ℝ}
local notation "B" => BoundaryPoint
local notation "Ω" => FreeSample

namespace Direction
variable (L : Direction A)

open HarmonicMass InnerProductSpace Metric

def profileAt (t : ℝ) (z : ℂ) :=
  pullZero (zoom 0 (exp_pos t)).inv DiameterGreen.potential z + pinK 0 (exp t) z

theorem profile_cont (t : ℝ) : ContinuousOn (profileAt t) Sobolev.D :=
  (pull_cont _ potential_cont potential_off).continuousOn.add (pinK_continuous 0 (exp_pos t))

theorem profile_represents (A : SmoothBasis) (t : ℝ) :
    Represents (rebase A 0 (exp t)) (profileAt t) := by
  intro f
  rw [rebase_eq A 0 (exp_pos t),map_add,Chart.embedding,ContinuousLinearMap.comp_apply,
    trace_read_at 0 (exp_pos t) f,pinK_represents 0 (exp_pos t) f,
    ← integral_add (Sobolev.Chart.test_integrable
      (pull_cont _ potential_cont potential_off).continuousOn f)
      (Sobolev.Chart.test_integrable (pinK_continuous 0 (exp_pos t)) f)]
  simp only [profileAt,add_mul]

theorem profile_eval (t : ℝ) {z : ℂ} (hz : z ∈ Sobolev.D) :
    profileAt t z = -2 * max t (time z) + correction (CayleyKernel.f z) +
      avg 0 (exp t) correction := by
  have hp : 0 < (Upper.f z).im := Upper.toHalf hz
  have h := green_test_at 0 (exp_pos t) hp
  rw [Semicircle.test,Upper.left hz,real_inner_comm,← pinK_inner 0 (exp_pos t)
    (mem_ball_zero_iff.mp hz),first_avg correction_cont 0 (exp_pos t)] at h
  have hn : 0 < ‖Upper.f z‖ := norm_pos_iff.mpr (fun e => by simp [e] at hp)
  have ht : truncated 0 (exp t) (Upper.f z) = max t (time z) := by
    rw [truncated,Complex.ofReal_zero,zero_sub,norm_neg,← exp_log hn,
      ← exp_strictMono.monotone.map_max,log_exp]
    exact congrArg (max t) (cayley_clock ⟨z,hz⟩)
  rw [profileAt,h,ht,sub_add_cancel]

end Direction

end Fixed
end Radius
end DiskDet.TripleAction.Strip
