import DiskDet.StripTiltFactor

/-! Admissibility of all linear combinations of radial observations. -/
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

variable {ι : Type*} [Fintype ι]


def combo (D : ι → Direction A) (c : ι → ℝ) : Direction A where
  Y := ∑ i, c i • (D i).Y
  hm := by
    have he : (∑ i, c i • (D i).Y) = fun ω => ∑ i, c i • (D i).Y ω := by
      funext ω
      simp only [Finset.sum_apply,Pi.smul_apply]
    rw [he]
    exact Finset.measurable_sum _ fun i _ => (measurable_const (a := c i)).smul (D i).hm
  linear := LinearNoise.sum _ _ fun i => (D i).linear.smul (c i)
  C := ∑ i, |c i| * (D i).C
  bound := by
    intro x r hx hr
    rw [covariance_comm,covariance_sum_left (fun i => (D i).linear.mem.const_smul (c i))
      (diff_mem A x r),Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [covariance_smul_left,covariance_comm,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((D i).bound hx hr) (abs_nonneg _)

def observe (D : ι → Direction A) (ω : Ω) (i : ι) := (D i).Y ω

omit [Fintype ι] in
theorem observe_meas (D : ι → Direction A) : Measurable (observe D) :=
  measurable_pi_lambda _ fun i => (D i).hm

theorem restricted_vector (D : ι → Direction A) {E : Set Ω} (he : MeasurableSet E)
    (hi : ∀ (d : ι → ℝ) (u : ℝ), ((combo D d).law u) E = freeSource E) :
    (freeSource.restrict E).map (observe D) = (freeSource E • freeSource).map (observe D) := by
  letI : IsFiniteMeasure (freeSource E • freeSource) := ⟨by
    rw [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    exact measure_lt_top _ _⟩
  apply Measure.ext_of_charFunDual
  funext f
  let c := fun i => f (Pi.basisFun ℝ ι i)
  have heq : f ∘ observe D = (combo D c).Y := by
    funext ω
    rw [Function.comp_apply,linear_projection]
    simp only [combo,c,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,observe]
  rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,
    Measure.map_map f.continuous.measurable (observe_meas D),
    Measure.map_map f.continuous.measurable (observe_meas D),heq,
    (combo D c).restricted he (hi c)]

end Direction

end Fixed
end Radius
end DiskDet.TripleAction.Strip
