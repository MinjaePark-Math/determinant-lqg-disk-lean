import DiskDet.StripBands

/-! From countably many bands to finite boundary measures in the weak topology.
The zero value on the exceptional set is never used in a probability law. -/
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

open TopologicalSpace

theorem weak_meas {f : W → Perimeter}
    (hf : Measurable (fun x => (finite (f x)).toMeasure)) : Measurable f := by
  have hp : Measurable (fun x => (padded (f x)).toMeasure) := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [padded,FiniteMeasure.toMeasure_add,Measure.add_apply]
    exact ((Measure.measurable_coe hs).comp hf).add measurable_const
  have hm : Measurable (massChart ∘ f) := by
    refine Measurable.prodMk (((Measure.measurable_coe MeasurableSet.univ).comp hp).ennreal_toNNReal) ?_
    have hn (x : W) := normalized_eval _ (padded_nonzero (f x))
    apply Measurable.subtype_mk
    apply Measure.measurable_of_measurable_coe
    intro s hs
    change Measurable (fun x : W => (padded (f x)).normalize.toMeasure s)
    simp only [hn,Measure.smul_apply,smul_eq_mul]
    exact ((Measure.measurable_coe MeasurableSet.univ).comp hp).inv.mul
      ((Measure.measurable_coe hs).comp hp)
  have he : (inferInstance : MeasurableSpace Perimeter) =
      MeasurableSpace.comap massChart inferInstance := by
    exact (BorelSpace.measurable_eq (α := Perimeter)).trans (Eq.trans ((congrArg (@borel Perimeter) massChart_inducing.eq_induced).trans borel_comap)
      (congrArg (MeasurableSpace.comap massChart) (BorelSpace.measurable_eq (α := ℝ≥0 × ProbabilityMeasure BoundaryPoint)).symm))
  apply measurable_iff_comap_le.mpr
  have hhm := measurable_iff_comap_le.mp hm
  rw [← MeasurableSpace.comap_comp] at hhm
  exact le_trans (congrArg (MeasurableSpace.comap f) he).le hhm

open scoped Classical in
def clip (μ : Measure BoundaryPoint) : Perimeter :=
  if h : μ univ < ∞ then (⟨μ,⟨h⟩⟩ : FiniteMeasure BoundaryPoint) else (0 : FiniteMeasure BoundaryPoint)

theorem clip_spec {μ : Measure BoundaryPoint} (h : μ univ < ∞) :
    (finite (clip μ)).toMeasure = μ := by
  rw [clip,dif_pos h]
  rfl

theorem clip_meas : Measurable clip := by
  classical
  refine weak_meas ?_
  have he : (fun μ => (finite (clip μ)).toMeasure) =
      (fun μ : Measure BoundaryPoint => if μ univ < ∞ then μ else 0) := by
    funext μ
    by_cases h : μ univ < ∞
    · rw [if_pos h,clip_spec h]
    rw [if_neg h,clip,dif_neg h]
    rfl
  rw [he]
  exact Measurable.ite (measurableSet_lt (Measure.measurable_coe MeasurableSet.univ) measurable_const)
    measurable_id measurable_const

theorem sum_test (μ ν : FiniteMeasure BoundaryPoint) (f : BoundaryPoint →ᵇ ℝ≥0) :
    (μ + ν).testAgainstNN f = μ.testAgainstNN f + ν.testAgainstNN f := by
  rw [← ENNReal.coe_inj,ENNReal.coe_add]
  simp only [FiniteMeasure.testAgainstNN_coe_eq,FiniteMeasure.toMeasure_add,lintegral_add_measure]

theorem add_limit {F G : ℕ → FiniteMeasure BoundaryPoint} {f g : FiniteMeasure BoundaryPoint}
    (hf : Tendsto F atTop (𝓝 f)) (hg : Tendsto G atTop (𝓝 g)) :
    Tendsto (fun n => F n + G n) atTop (𝓝 (f + g)) := by
  rw [FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto] at *
  intro h
  simp only [sum_test]
  exact (hf h).add (hg h)

theorem remove_tail {F G : ℕ → FiniteMeasure BoundaryPoint} {f : FiniteMeasure BoundaryPoint}
    (h : ∀ i, F i + G i = f) (hg : Tendsto G atTop (𝓝 0)) :
    Tendsto F atTop (𝓝 f) := by
  rw [FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto] at *
  intro t
  have he (i) : (F i).testAgainstNN t = f.testAgainstNN t - (G i).testAgainstNN t := by
    rw [← h i,sum_test,add_tsub_cancel_right]
  simp_rw [he]
  simpa only [FiniteMeasure.zero_testAgainstNN_apply,tsub_zero] using
    (tendsto_const_nhds (x := f.testAgainstNN t)).sub (hg t)

end Radius
end DiskDet.TripleAction.Strip
