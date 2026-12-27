import DiskDet.StripDiskProfile

/-! After pinning, the change to the disk field is the radial covariance evaluated at strip time. -/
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

open HarmonicMass

def base (A : SmoothBasis) (t : ℝ) :=
  covariance (meanAt A 0) (DiameterGreen.radial A t) freeSource

theorem profile_gap (A : SmoothBasis) (t : ℝ) {z : ℂ} (hz : z ∈ Sobolev.D) :
    profileAt t z - profileAt 0 z - base A t = Grid.ramp 0 t (time z) := by
  have hc : covariance (DiameterGreen.radial A (time z)) (DiameterGreen.radial A t) freeSource =
      Grid.ramp 0 t (time z) := by
    rw [radial_cov]
    simp only [Grid.ramp,ContinuousMap.coe_mk,abs_zero,sub_zero]
    ring
  rw [← hc,profile_eval t hz,profile_eval 0 hz,DiameterGreen.radial,
    covariance_sub_left (mean_memLp A _) (mean_memLp A 0) (radial_memLp A t),base,
    DiameterGreen.radial,covariance_sub_right (mean_memLp A _) (mean_memLp A _) (mean_memLp A _),
    covariance_sub_right (mean_memLp A _) (mean_memLp A _) (mean_memLp A _),
    mean_cov,mean_cov,mean_cov,mean_cov]
  ring

def pinnedVector (A : SmoothBasis) (t : ℝ) := vector A t - base A t • oneImage

theorem pinned_read (A : SmoothBasis) (t : ℝ) (f : Test) :
    readTest f (pinnedVector A t) = ∫ z in Sobolev.D, Grid.ramp 0 t (time z) * f.val z := by
  have h₀ := profile_represents A 0 f
  rw [exp_zero] at h₀
  have h := (Sobolev.Chart.test_integrable (continuousOn_const (c := (1:ℝ))) f).const_mul (base A t)
  have hf : IntegrableOn (fun z => profileAt t z * f.val z - profileAt 0 z * f.val z) Sobolev.D :=
    (Sobolev.Chart.test_integrable (profile_cont t) f).sub
      (Sobolev.Chart.test_integrable (profile_cont 0) f)
  rw [pinnedVector,vector,map_sub,map_sub,map_smul,smul_eq_mul,profile_represents A t f,h₀,
    oneImage,read_plane,← integral_const_mul,
    ← integral_sub (Sobolev.Chart.test_integrable (profile_cont t) f)
      (Sobolev.Chart.test_integrable (profile_cont 0) f),
    ← integral_sub hf h]
  apply setIntegral_congr_fun measurableSet_ball
  intro z hz
  dsimp only
  rw [← profile_gap A t hz]
  ring

end Direction

end Fixed
end Radius
end DiskDet.TripleAction.Strip
