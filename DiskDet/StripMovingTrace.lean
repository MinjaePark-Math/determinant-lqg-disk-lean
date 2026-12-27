import DiskDet.StripMovingSample

/-! Dilation of semicircle trace vectors and pullback of the corresponding Gaussian probes. -/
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

open scoped InnerProductSpace
open GaussianSeries
variable (hr : 0 < r) (hs : 0 < s)

include hs in
theorem dilate_arc {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    (zoom 0 hr).act (Semicircle.chart (circleMap ((0:ℝ):ℂ) s θ)) =
      Semicircle.chart (circleMap ((0:ℝ):ℂ) (r*s) θ) := by
  have hp := arch_pos 0 hs hθ
  rw [zoom_action 0 hr hp]
  simp [Semicircle.window,Semicircle.loc,circleMap,mul_assoc]

include hs in
theorem dilate_value (f : Test) :
    traceValue 0 (r*s) f = traceValue 0 s ((zoom 0 hr).pull f) := by
  unfold traceValue avg
  rw [intervalIntegral.integral_of_le pi_pos.le,intervalIntegral.integral_of_le pi_pos.le,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  simp only [Function.comp_apply]
  rw [Sobolev.Chart.pull_eq _ _ (mem_ball_zero_iff.mpr (chart_lt (arch_pos 0 hs hθ))),
    dilate_arc hr hs hθ]

theorem dilate_trace (u : H0) :
    traceMap 0 (mul_pos hr hs) u = traceMap 0 hs ((zoom 0 hr).unitary u) := by
  have h : (fun v => traceMap 0 (mul_pos hr hs) v) =
      (fun v => traceMap 0 hs ((zoom 0 hr).unitary v)) := by
    apply dense_into.equalizer (by fun_prop) (by fun_prop)
    funext f
    simp only [Function.comp_apply,Sobolev.Chart.unitary_into,trace_apply,dilate_value hr hs]
  exact congrFun h u

theorem dilate_vector :
    (zoom 0 hr).unitary (traceVector 0 (mul_pos hr hs)) = traceVector 0 hs := by
  apply ext_inner_right ℝ
  intro u
  obtain ⟨v,rfl⟩ := (zoom 0 hr).unitary.surjective u
  rw [LinearIsometryEquiv.inner_map_map,trace_inner,trace_inner,dilate_trace hr hs]

def testProbe (i : ℕ) := (coefficient (A.e i)).comp (zoom 0 hr).dual

include hs in
theorem probe_pair (i : ℕ) :
    ⟪probeVector (bulk A.e) (testProbe A hr i),bulkVector A 0 (r*s)⟫_ℝ =
      traceValue 0 s (A.e i) := by
  rw [← covector_proj,bulk_covector_eq A 0 (mul_pos hr hs)]
  change coefficient (A.e i) ((zoom 0 hr).dual (observe (toL2 (traceVector 0 (mul_pos hr hs))))) = _
  rw [Sobolev.Chart.intertwine,coefficient_energy]
  change ⟪(zoom 0 hr).unitary (traceVector 0 (mul_pos hr hs)),into (A.e i)⟫_ℝ = _
  rw [dilate_vector hr hs,trace_inner,trace_apply]

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
