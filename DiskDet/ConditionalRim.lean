import DiskDet.ModeFiltration

/-! # Conditional boundary lengths as probability kernel averages -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
noncomputable section
namespace DiskDet.Sobolev.Change

open ModeChange ModeChange.TranslationTail Chart.Barrier
open Chart.Barrier.Shift
attribute [local instance] boundarySecondCountable boundaryBorel

namespace Forecast

open SequenceLaw RecoveredModes
open scoped ProbabilityTheory

variable (μ : Measure Seq) [IsProbabilityMeasure μ]
    {ν : Seq → ProbabilityMeasure Boundary} (hν : Measurable ν)

def boundaryKernel {ν : Seq → ProbabilityMeasure Boundary} (hν : Measurable ν) :
    Kernel Seq Boundary :=
  ⟨fun x => (ν x).toMeasure,measurable_subtype_coe.comp hν⟩

instance : IsMarkovKernel (boundaryKernel hν) := ⟨fun x => (ν x).prop⟩

def predictB (n : ℕ) (x : Fin (2*n) → ℝ) : ProbabilityMeasure Boundary :=
  ⟨(boundaryKernel hν ∘ₖ forecast μ n) x, inferInstance⟩

theorem predictB_meas (n : ℕ) : Measurable (predictB μ hν n) :=
  (boundaryKernel hν ∘ₖ forecast μ n).measurable.subtype_mk

theorem predictB_eq (n : ℕ) (f : C(Boundary,ℝ)) :
    RecoveredModes.test f ∘ predictB μ hν n ∘ firstModes (2*n) =ᵐ[μ]
      condExp (modes n) μ (RecoveredModes.test f ∘ ν) := by
  have hc : Continuous (RecoveredModes.test f) := ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup f f.continuous ‖f‖ f.norm_coe_le_norm)
  have hi : Integrable (RecoveredModes.test f ∘ ν) μ := by
    refine (integrable_const ‖f‖).mono' (hc.measurable.comp hν).aestronglyMeasurable ?_
    refine ae_of_all _ fun x => ?_
    simpa only [RecoveredModes.test,Function.comp_apply,Measure.real,measure_univ,ENNReal.toReal_one,mul_one]
      using norm_integral_le_of_norm_le_const (ae_of_all (ν x).toMeasure fun b => f.norm_coe_le_norm b)
  filter_upwards [condExp_ae_eq_integral_condDistrib_id (measurable_firstModes (2*n)) hi]
    with x hx
  apply Eq.trans _ hx.symm
  have hi' : Integrable f ((boundaryKernel hν ∘ₖ forecast μ n) (firstModes (2*n) x)) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact Kernel.integral_comp hi'

theorem predictB_limit :
    ∀ᵐ x ∂μ, Tendsto (fun n => predictB μ hν n (firstModes (2*n) x)) atTop (𝓝 (ν x)) := by
  have ht : StronglyMeasurable[⨆ n, modes n] ν := by rw [terminal]; exact hν.stronglyMeasurable
  exact perimeter_tendsto modes (νs := fun n => predictB μ hν n ∘ firstModes (2*n)) ht
    (predictB_eq μ hν)

end Forecast

end DiskDet.Sobolev.Change

