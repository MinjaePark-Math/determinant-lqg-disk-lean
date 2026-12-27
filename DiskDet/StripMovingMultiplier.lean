import DiskDet.StripMovingField
import DiskDet.RadialIdentification

/-! Removal of the logarithmic derivative from the harmonic boundary length under a chart. -/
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

open Metric
local notation "U" => UniformEmbedding.Boundary
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
variable (ha : a ∈ Ioo (0:ℝ) 2)

def multiplier (a : ℝ) (t g : Triple) (u : U) :=
  Palm.stretch a (-(boundaryCharge a * logTerm t g u.val))

theorem extension (a : ℝ) (t g : Triple) : ∃ d : C(ℂ, ℝ),
    EqOn d (fun z => -(boundaryCharge a * logTerm t g z)) (closedBall 0 1) := by
  have hd : ContinuousOn (deriv (normalize t g)) (closedBall (0 : ℂ) 1) :=
    fun _ hz => (analytic_closed t g hz).deriv.continuousAt.continuousWithinAt
  have hl : ContinuousOn (logTerm t g) (closedBall (0 : ℂ) 1) :=
    hd.norm.log (fun _ hz => norm_ne_zero_iff.mpr (deriv_closed_ne_zero t g hz))
  have hc : ContinuousOn (fun z => -(boundaryCharge a * logTerm t g z))
      (closedBall (0:ℂ) 1) := (continuousOn_const.mul hl).neg
  let f : C(closedBall (0 : ℂ) 1,ℝ) := ⟨_,continuousOn_iff_continuous_restrict.mp hc⟩
  obtain ⟨F,hF⟩ := f.exists_restrict_eq isClosed_closedBall
  exact ⟨F,fun z hz => DFunLike.congr_fun hF ⟨z,hz⟩⟩

theorem multiplier_meas (a : ℝ) (t g : Triple) : Measurable (multiplier a t g) := by
  obtain ⟨d,hd⟩ := extension a t g
  have he : multiplier a t g = fun z : U => Palm.stretch a (d z.val) := by
    funext z
    rw [multiplier,hd (mem_closedBall_zero_iff.mpr z.property.le)]
  rw [he]
  exact (measurable_const.mul (d.continuous.measurable.comp measurable_subtype_coe)).exp.ennreal_ofReal

theorem uncharged (t g : Triple) :
    ∀ᵐ x ∂Pstd, ∀ k : ℝ, Palm.lengthOf ha.1 ha.2 (Palm.pulled t g 0 Palm.rays (x,k)) =
      Palm.stretch a k • (((sub_limit ha.1 ha.2 x).toMeasure.map
        (TripleAction.edge g t)).withDensity (multiplier a t g)) := by
  obtain ⟨j,hj,D,hd,hfull,hr⟩ := Palm.support_set ha.1 ha.2
  obtain ⟨d,he⟩ := extension a t g
  filter_upwards [Palm.recentered_chart t g 0 hd hfull,
    Palm.recentered_chart t g (boundaryCharge a) hd hfull,
    Palm.covariance_all_constants ha.1 ha.2 t g] with x h₀ hQ hc k
  have he' : multiplier a t g = fun z : U => Palm.stretch a (d z.val) := by
    funext z
    rw [multiplier,he (mem_closedBall_zero_iff.mpr z.property.le)]
  rw [he',← withDensity_smul_measure,← hc k]
  apply Palm.multiply_length ha.1 ha.2 hj (hr _ (hQ k)) (hr _ (h₀ k)) d
  intro i
  rw [Palm.pulled,Palm.pulled,he (mem_closedBall_zero_iff.mpr (Palm.rays_lt i).le)]
  ring

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
