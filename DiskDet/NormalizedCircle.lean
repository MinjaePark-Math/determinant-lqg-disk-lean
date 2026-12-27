import DiskDet.CircleDimension

/-! # Probability normalization and dimension in Lemma A.2 -/
open MeasureTheory Complex Set Metric Filter InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicKernel

namespace Chart
open HarmonicMass HalfPlane
local notation "Pstd" => Loops.coordinateLaw 1
attribute [local instance] prob_std

variable (c : Chart) {ι : Type} [Fintype ι]

open UniformEmbedding ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Barrier

open PerimeterDimension

/-- Division by total mass. The zero measure is sent to zero. -/
def unit (M : Measure Boundary) : Measure Boundary := (M univ)⁻¹ • M

theorem unit_meas : Measurable unit := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  simp only [unit,Measure.smul_apply,smul_eq_mul]
  exact (Measure.measurable_coe MeasurableSet.univ).inv.mul (Measure.measurable_coe hS)

theorem unit_equivalent (M : Measure Boundary) [IsFiniteMeasure M] :
    unit M ≪ M ∧ M ≪ unit M := by
  constructor
  · intro S hS
    rw [unit,Measure.smul_apply,smul_eq_mul,hS,mul_zero]
  · intro S hS
    rw [unit,Measure.smul_apply,smul_eq_mul] at hS
    exact (mul_eq_zero.mp hS).resolve_left (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))

theorem unit_prob (M : Measure Boundary) [IsFiniteMeasure M] (h : M.support = univ) :
    IsProbabilityMeasure (unit M) := by
  let z : Boundary := ⟨1,norm_one⟩
  have hz : z ∈ M.support := by simp [h]
  have hp := (Measure.mem_support_iff_forall z).mp hz univ univ_mem
  constructor
  rw [unit,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hp.ne' (measure_ne_top _ _)]

theorem unit_dim (M : Measure Boundary) [IsFiniteMeasure M] :
    fullMassDimension (unit M) = fullMassDimension M :=
  dimension_of_equivalent (unit_equivalent M).1 (unit_equivalent M).2

theorem unit_support (M : Measure Boundary) [IsFiniteMeasure M] :
    (unit M).support = M.support :=
  Subset.antisymm (unit_equivalent M).1.support_mono (unit_equivalent M).2.support_mono

/-- Subcritical radial part of Lemma A.2, before comparison with semicircle lengths. -/
theorem subcritical_dimension {a : ℝ} (ha : 0 < a) (ha' : a < 2) :
    ∃ C : (ℕ → ℝ) → FiniteMeasure Boundary,
      Measurable (fun x => (C x : Measure Boundary)) ∧
      (∀ (r : ℕ → ℝ) (hr : ∀ i, 0 < r i ∧ r i < 1), Tendsto r atTop (𝓝 1) →
        CriticalLength.InProbability Pstd
          (fun i => radialMeasure arcLaw a (hr i).1 (hr i).2) C) ∧
      (Pstd).bind (fun x => (C x : Measure Boundary)) = arcLaw ∧
      ∀ᵐ x ∂Pstd, (C x : Measure Boundary).support = univ ∧ NoAtoms (C x : Measure Boundary) ∧
        IsProbabilityMeasure (unit (C x)) ∧
        fullMassDimension (unit (C x)) = ENNReal.ofReal (1-a^2/4) := by
  obtain ⟨s,C,hs,hm,hl,_,hf⟩ := subcritical_exists ha ha'
  refine ⟨C,hm,fun r hr ht => ?_,intensity ha ha' hs.tendsto_atTop hm hl,?_⟩
  · exact Arbitrary.arbitrary_sequence ha ha' hs.tendsto_atTop hl (fun i => ⟨r i,hr i⟩) ht
  · filter_upwards [hf,no_atoms_of_weak_limit ha ha' hs.tendsto_atTop hl,
      Thick.exact_dimension ha ha' hs.tendsto_atTop hm hl hf] with x hx hna hd
    exact ⟨hx,hna,unit_prob _ hx,(unit_dim _).trans hd⟩


end Barrier

end Chart
end DiskDet.Sobolev

