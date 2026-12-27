import DiskDet.StripRegion
import DiskDet.SemicircleSubcriticalIdentity

/-! Weak convergence on half bands. The boundary of each half is finite. -/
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

theorem right_frontier : Set.Finite (frontier right) := by
  apply (ends_finite.union (abs_level 0)).subset
  intro u hu
  by_cases hr : regular u
  · right
    have hp : ContinuousAt (fun z : B => (1:ℂ)+z.val) u := by fun_prop
    have hn : ContinuousAt (fun z : B => (1:ℂ)-z.val) u := by fun_prop
    have ht : Tendsto (fun z : B => time z.val) (𝓝 u) (𝓝 (time u.val)) :=
      (hp.norm.log (norm_ne_zero_iff.mpr hr.1)).sub
        (hn.norm.log (norm_ne_zero_iff.mpr hr.2))
    rcases lt_trichotomy (time u.val) 0 with h|h|h
    · obtain ⟨z,hz,hf⟩ := ((mem_closure_iff_frequently.mp hu.1).and_eventually
        (ht.eventually_lt_const h)).exists
      exact (not_lt.mpr (show 0 ≤ time z.val from hz) hf).elim
    · exact ⟨hr,abs_eq_zero.mpr h⟩
    · exact (hu.2 (mem_interior_iff_mem_nhds.mpr
        ((ht.eventually_const_lt h).mono fun _ h' => h'.le))).elim
  exact Or.inl hr

def approx (a r : ℝ) (k : ℕ) (ω : Ω) :=
  remove k A (path A) a (fun x => criticalScale a • arcLength A a r x) ω

theorem approx_weak (ha : a ∈ Ioo (0:ℝ) 2) {v : ℕ → ℝ} (hv : ∀ n, 0 < v n)
    (ht : Tendsto v atTop (𝓝[>] 0)) (k : ℕ) :
    InProbability freeSource (fun n => approx A a (v n) k)
      (remove k A (path A) a (low ha).value) := by
  intro u hu
  obtain ⟨s,hs,hh⟩ := subcritical_arcLength_weak A ha hv ht u hu
  refine ⟨s,hs,?_⟩
  filter_upwards [hh,Semicircle.length_properties ha] with ω hw hm
  have hsc : Tendsto (fun n => criticalScale a • arcLength A a (v (u (s n))) ω)
      atTop (𝓝 (criticalScale a • lengthLimit ha ω)) := by
    apply FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mpr
    intro g
    simp only [FiniteMeasure.smul_testAgainstNN_apply,smul_eq_mul]
    exact (FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mp hw g).const_mul _
  have hn : NoAtoms (criticalScale a • lengthLimit ha ω).toMeasure := by
    letI := hm.2.1
    change NoAtoms ((criticalScale a : ℝ≥0∞) • (lengthLimit ha ω).toMeasure)
    exact ⟨fun z => Measure.smul_absolutelyContinuous (measure_singleton z)⟩
  have ht' := weighted_limit (band_limit hsc hn k)
    (tendsto_const_nhds (x := tilt k (fullMean A 0 1 ω) (path A ω) a))
  exact ht'

theorem approx_limit (ha : a ∈ Ioo (0:ℝ) 2) {v : ℕ → ℝ} (hv : ∀ n, 0 < v n)
    (ht : Tendsto v atTop (𝓝[>] 0)) (k : ℕ) {E : Set B} (he : E = right ∨ E = rightᶜ) :
    InProbability freeSource (fun n ω => (approx A a (v n) k ω).toMeasure E)
      (fun ω => ((projection A).lateral a (low ha)).part k ω E) := by
  have hf : Set.Finite (frontier E) := by
    rcases he with rfl|rfl
    · exact right_frontier
    rw [frontier_compl]
    exact right_frontier
  intro u hu
  obtain ⟨s,hs,hh⟩ := approx_weak A ha hv ht k u hu
  refine ⟨s,hs,?_⟩
  filter_upwards [hh,(projection A).subcritical ha] with ω ht' hp
  have hn' := hp.2 k
  rw [Projection.lateral_eq] at hn'
  rw [Projection.lateral_eq]
  have hz := ENNReal.tendsto_coe.mpr (set_limit ht' (E := E) (hf.measure_zero
    ((remove k (projection A).basis (projection A).path a (low ha).value ω).toMeasure)))
  simp only [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hz
  exact hz

end Fixed
end Radius
end DiskDet.TripleAction.Strip
