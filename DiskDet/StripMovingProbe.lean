import DiskDet.StripMovingTrace

/-! The first Gaussian sequence after dilation and its pairings with the original sequence. -/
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
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local notation "H" => Lp ℝ 2 Pstd
local notation "G" => Lp ℝ 2 freeSource
variable (hr : 0 < r) (hs : 0 < s)

theorem first : MeasurePreserving (@Prod.fst (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd :=
  measurePreserving_fst

def liftFirst : H →ₗᵢ[ℝ] G := Lp.compMeasurePreservingₗᵢ ℝ _ first

def liftMoved : H →ₗᵢ[ℝ] G := Lp.compMeasurePreservingₗᵢ ℝ _ (first.comp (preserving A c))

theorem read_bulk (i : ℕ) :
    ∀ᵐ ω ∂freeSource, coefficient (A.e i) (freeBulk A ω) = ω.1 i := by
  let p := probes A.e A.ortho
  have h := FixedBoundary.recover_bulk (bulk A.e) (bulk_summable A.e A.ortho)
    p.bulk p.bulk_v (by norm_num : (0:ℝ) < 1)
  rw [TwoCharge.standard_source] at h
  filter_upwards [first.quasiMeasurePreserving.ae h] with ω hω
  exact congrFun hω i

theorem moved_coord (i : ℕ) :
    liftMoved A (zoom 0 hr) (coord i) = liftFirst (probeVector (bulk A.e) (testProbe A hr i)) := by
  let q := zoom 0 hr
  have he : ⇑(coord i) =ᵐ[Pstd] fun ω => ω i := by
    unfold coord
    exact MemLp.coeFn_toLp _
  have hp := probe_ae (bulk A.e) (bulk_summable A.e A.ortho) (testProbe A hr i)
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (coord i) (first.comp (preserving A q)),
    Lp.coeFn_compMeasurePreserving (probeVector (bulk A.e) (testProbe A hr i)) first,
    (first.comp (preserving A q)).quasiMeasurePreserving.ae he,
    first.quasiMeasurePreserving.ae hp,move_ae A q,
    (preserving A q).quasiMeasurePreserving.ae (read_bulk A i)] with ω h₁ h₂ h₃ h₄ h₅ h₆
  exact (h₁.trans h₃).trans (h₆.symm.trans ((congrArg (coefficient (A.e i)) h₅.1).trans
    (h₂.trans h₄).symm))

include hs in
theorem moved_pair (i : ℕ) :
    ⟪liftMoved A (zoom 0 hr) (coord i),liftFirst (bulkVector A 0 (r*s))⟫_ℝ =
      traceValue 0 s (A.e i) := by
  rw [moved_coord,LinearIsometry.inner_map_map,probe_pair A hr hs]

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
