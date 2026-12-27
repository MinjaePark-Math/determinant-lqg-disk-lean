import DiskDet.StripMoveBand
import DiskDet.StripAssembled

/-! A common transport also fixes the critical limit. All charges in any countable family can be coupled. -/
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

def endpoint (A : SmoothBasis) (ω : Ω) (k : ℕ) :=
  ((projection A).lateral 2 high).part k ω

theorem endpoint_meas (A : SmoothBasis) : Measurable (endpoint A) :=
  measurable_pi_lambda _ fun k => (((projection A).lateral 2 high).part k).measurable

theorem move_endpoint (u : ℝ) :
    ∀ᵐ ω ∂L.law u, endpoint A (L.move u ω) = endpoint A ω := by
  have h := approach_stationary A (show (2-1/128:ℝ) ∈ Ico (2-1/128:ℝ) 2 from
    ⟨le_rfl,by norm_num⟩)
  suffices hh : ∀ k, ∀ᵐ ω ∂L.law u, endpoint A (L.move u ω) k = endpoint A ω k from
    (ae_all_iff.mpr hh).mono fun _ hh' => funext hh'
  intro k
  obtain ⟨s,_,hs⟩ := (projection A).bands_converge h.subcritical h.limit k id strictMono_id
  filter_upwards [(L.ac u).ae_le hs,(L.move_preserving u).quasiMeasurePreserving.ae hs,
    ae_all_iff.mpr (fun i => L.move_band u (h.subcritical (s i)) k)] with ω h₁ h₂ he
  exact congrArg FiniteMeasure.toMeasure (tendsto_nhds_unique h₂ (h₁.congr'
    (Eventually.of_forall (fun i => (he i).symm))))

variable {ι : Type*} [Countable ι] {c : ι → ℝ}

def lengths (A : SmoothBasis) (hc : ∀ i, c i ∈ Ioo (0:ℝ) 2) (ω : Ω) :=
  (endpoint A ω,fun i => bands A (hc i) ω)

omit [Countable ι] in
theorem lengths_meas (A : SmoothBasis) (hc : ∀ i, c i ∈ Ioo (0:ℝ) 2) : Measurable (lengths A hc) :=
  (endpoint_meas A).prodMk (measurable_pi_lambda _ fun i => bands_meas A (hc i))

theorem move_lengths (u : ℝ) (hc : ∀ i, c i ∈ Ioo (0:ℝ) 2) :
    ∀ᵐ ω ∂L.law u, lengths A hc (L.move u ω) = lengths A hc ω := by
  filter_upwards [L.move_endpoint u, ae_all_iff.mpr fun i => L.move_bands u (hc i)] with ω h k
  exact Prod.ext h (funext k)

theorem independent_lengths (A : SmoothBasis) (hc : ∀ i, c i ∈ Ioo (0:ℝ) 2) :
    IndepFun (path A) (lengths A hc) freeSource := by
  apply independent_path (lengths_meas A hc)
  intro J d u
  let K := combo (readings A J) d
  exact K.of_move (lengths_meas A hc) u (K.move_lengths u hc)

end Direction

end Fixed
end Radius
end DiskDet.TripleAction.Strip
