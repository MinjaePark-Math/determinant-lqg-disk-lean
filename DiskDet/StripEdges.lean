import DiskDet.StripLevel
import DiskDet.StripRestriction
import DiskDet.CriticalSemicircle

/-! Convergence of the actual rescaled circle lengths on every strip band. -/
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
open Real Semicircle
local notation "B" => BoundaryPoint

theorem frontier_finite (k : ℕ) : Set.Finite (frontier {u | side k u}) := by
  refine (ends_finite.union ((abs_level k).union (abs_level (k+1)))).subset ?_
  intro u hu
  by_cases hr : regular u
  · right
    have hp : ContinuousAt (fun z : B => (1:ℂ)+z.val) u := by fun_prop
    have hn : ContinuousAt (fun z : B => (1:ℂ)-z.val) u := by fun_prop
    have ht : Tendsto (fun z : B => |time z.val|) (𝓝 u) (𝓝 |time u.val|) :=
      ((hp.norm.log (norm_ne_zero_iff.mpr hr.1)).sub
        (hn.norm.log (norm_ne_zero_iff.mpr hr.2))).abs
    have hh := mem_closure_iff_frequently.mp hu.1
    rcases lt_trichotomy |time u.val| k with hlo|he|hlo
    · obtain ⟨z,hz,hf⟩ := (hh.and_eventually (ht.eventually_lt_const hlo)).exists
      exact (not_lt.mpr hz.2.2.1 hf).elim
    · exact Or.inl ⟨hr,he⟩
    rcases lt_trichotomy |time u.val| (k+1) with hhi|he|hhi
    · exfalso
      apply hu.2
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [hp.eventually_ne hr.1,hn.eventually_ne hr.2,
        ht.eventually_const_lt hlo,ht.eventually_lt_const hhi] with z a b c d
      exact ⟨a,b,c.le,d⟩
    · exact Or.inr ⟨hr,he⟩
    · obtain ⟨z,hz,hf⟩ := (hh.and_eventually (ht.eventually_const_lt hhi)).exists
      exact (not_lt.mpr hf.le hz.2.2.2).elim
  · exact Or.inl hr

def band (k : ℕ) (μ : FiniteMeasure UniformEmbedding.Boundary) :=
  (μ.map rim.symm).restrict {u | side k u}

theorem band_limit {ν : ℕ → FiniteMeasure UniformEmbedding.Boundary}
    {μ : FiniteMeasure UniformEmbedding.Boundary} (h : Tendsto ν atTop (𝓝 μ))
    (hn : NoAtoms (μ : Measure UniformEmbedding.Boundary)) (k : ℕ) :
    Tendsto (fun n => band k (ν n)) atTop (𝓝 (band k μ)) := by
  apply restrict_limit (FiniteMeasure.tendsto_map_of_tendsto_of_continuous ν μ h
    rim.symm.continuous) (side_meas k)
  rw [FiniteMeasure.toMeasure_map,Measure.map_apply rim.symm.continuous.measurable
    isClosed_frontier.measurableSet]
  exact ((frontier_finite k).preimage rim.symm.injective.injOn).measure_zero _

theorem free_bands {c : ℕ → ℝ} (hc : ∀ n, c n ∈ Ioo (0:ℝ) 2) (ht : Tendsto c atTop (𝓝 2))
    (k : ℕ) :
    InProbability freeSource
      (fun n x => band k (criticalScale (c n) • lengthLimit (hc n) x))
      (fun x => band k (criticalLength x)) := by
  intro u hu
  obtain ⟨v,hv,hw⟩ := Semicircle.critical_passage hc ht u hu
  refine ⟨v,hv,?_⟩
  filter_upwards [hw,critical_geometry] with x hx he
  exact band_limit hx he.2.1 k

end Fixed
end Radius
end DiskDet.TripleAction.Strip
