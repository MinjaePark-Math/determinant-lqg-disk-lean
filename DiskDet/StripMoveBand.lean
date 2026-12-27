import DiskDet.StripMoveBounds

/-! Recover the full lateral measure on every band, on the same sample after transport. -/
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

theorem move_band (u : ℝ) (ha : a ∈ Ioo (0:ℝ) 2) (k : ℕ) :
    ∀ᵐ ω ∂L.law u, ((projection A).lateral a (low ha)).onBand k (L.move u ω) =
      ((projection A).lateral a (low ha)).onBand k ω := by
  let v := fun i : ℕ => (1:ℝ) / (i+1)
  have hp (i) : 0 < v i := by unfold v; positivity
  have hl : Tendsto v atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto v atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hl,Eventually.of_forall hp⟩
  obtain ⟨s,hs,h⟩ := approx_weak A ha hp ht k id strictMono_id
  have hv : Tendsto (fun i => L.delta a u (v (s i))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hl.comp hs.tendsto_atTop).const_mul (|-(a/2)*u| * L.C)
  filter_upwards [(L.ac u).ae_le h,(L.move_preserving u).quasiMeasurePreserving.ae h,
    ae_all_iff.mpr (fun i => L.move_bounds u ha.1 (hp (s i)) k)] with ω h₁ h₂ hb
  have he := tendsto_nhds_unique h₂ (squeeze_arc hv h₁ hb)
  have eq (z : Ω) : ((projection A).lateral a (low ha)).onBand k z =
      remove k A (path A) a (low ha).value z :=
    FiniteMeasure.toMeasure_injective ((projection A).lateral_eq a (low ha) k z)
  exact (eq _).trans (he.trans (eq _).symm)

def bands (A : SmoothBasis) (ha : a ∈ Ioo (0:ℝ) 2) (ω : Ω) (k : ℕ) :=
  ((projection A).lateral a (low ha)).part k ω

theorem bands_meas (A : SmoothBasis) (ha : a ∈ Ioo (0:ℝ) 2) : Measurable (bands A ha) :=
  measurable_pi_lambda _ fun k => ((projection A).lateral a (low ha)).part k |>.measurable

theorem move_bands (u : ℝ) (ha : a ∈ Ioo (0:ℝ) 2) :
    ∀ᵐ ω ∂L.law u, bands A ha (L.move u ω) = bands A ha ω :=
  (ae_all_iff.mpr (fun k => L.move_band u ha k)).mono fun _ h => funext fun i => congrArg FiniteMeasure.toMeasure (h i)

theorem independent_bands (A : SmoothBasis) (ha : a ∈ Ioo (0:ℝ) 2) :
    IndepFun (path A) (bands A ha) freeSource := by
  apply independent_path (bands_meas A ha)
  intro J c u
  let K := combo (readings A J) c
  exact K.of_move (bands_meas A ha) u (K.move_bands u ha)

end Direction

end Fixed
end Radius
end DiskDet.TripleAction.Strip
