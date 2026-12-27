import DiskDet.RadialWeighting
import DiskDet.DiskPerimeter

/-! # Explicit sampling in the radial three-point chart -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
noncomputable section
namespace DiskDet.Sobolev.Change

open ModeChange ModeChange.TranslationTail Chart.Barrier
open Chart.Barrier.Shift
attribute [local instance] boundarySecondCountable boundaryBorel

namespace ThreePoint

open Subcritical DiskInsertions
local notation "Pstd" => Loops.coordinateLaw 1
attribute [local instance] Chart.prob_std

variable {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) 2)

def mass (x : Seq) := Insert.perimeter β (circle hβ) x

def data := KernelLength.data
  (insertedKernel (boundaryCharge β) β (circle hβ) (circle_meas hβ))

def draw : Seq → Record := (data hβ).state ∘ affine (boundaryCharge β) β

theorem draw_meas : Measurable (draw hβ) :=
  (data hβ).measurable_state.comp (measurable_affine _ _)

def source := Insert.biasLaw β (circle hβ)

theorem source_ac : source hβ ≪ Pstd := Insert.bias_ac _ _

theorem sampled : (source hβ).map (draw hβ) = (radialRecord hβ).toMeasure :=
  (radial_pushforward hβ).symm

instance : IsProbabilityMeasure (source hβ) := by
  constructor
  have h := congrArg (fun μ : Measure Record => μ univ) (sampled hβ)
  simpa [Measure.map_apply (draw_meas hβ) MeasurableSet.univ] using h

theorem sample_length :
    ∀ᵐ x ∂source hβ, (draw hβ x).2.toMeasure =
      (unit (Insert.rawLength β (circle hβ x))).map rim := by
  filter_upwards [(source_ac hβ).ae_le (circle_perimeter hβ)] with x hx
  exact (record_at (circle_meas hβ) (radial_charge_pos hβ) hx).2

theorem sample_harmonic :
    ∀ᵐ x ∂source hβ, boundaryCharge β • Raw.harmonicPart (draw hβ x).1 =
      harmonicDistribution x + β • logField := by
  have hn := (radial_charge_pos hβ).ne'
  filter_upwards [(source_ac hβ).ae_le (Raw.affine_harmonic_ae (boundaryCharge β) β)] with x hx
  change boundaryCharge β • Raw.harmonicPart (affine (boundaryCharge β) β x) = _
  rw [hx,smul_add,smul_smul,smul_smul,mul_inv_cancel₀ hn,one_smul,mul_div_cancel₀ _ hn]
  rfl

def correction (x : Seq) := -(2 / β) * Real.log (mass hβ x).toReal

theorem correction_meas : Measurable (correction hβ) :=
  measurable_const.mul (Insert.perimeter_meas β (circle_meas hβ)).ennreal_toReal.log

def harmonic (x : Seq) :=
  harmonicDistribution x + β • logField + correction hβ x • oneImage

theorem harmonic_meas : Measurable (harmonic hβ) :=
  (measurable_harmonicDistribution.add measurable_const).add
    ((correction_meas hβ).smul measurable_const)

theorem harmonic_ae : ∀ᵐ x ∂source hβ, WeakHarmonic (harmonic hβ x) := by
  have hl : WeakHarmonic logField := by
    apply isClosed_weakHarmonic.mem_of_tendsto logField_hasSum.tendsto_sum_nat
    refine Eventually.of_forall fun n t => ?_
    simp only [map_sum,map_smul,fun i => weakHarmonic_mode i t,smul_zero,Finset.sum_const_zero]
  filter_upwards [(source_ac hβ).ae_le harmonic_represents] with x hx
  exact ((hx.1.weakHarmonic hx.2.1).add (hl.smul _)).add (weakHarmonic_one.smul _)

end ThreePoint

end DiskDet.Sobolev.Change

