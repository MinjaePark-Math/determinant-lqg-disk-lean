import DiskDet.SequenceLaw
import DiskDet.ShiftExtension
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Orthogonal pair rotations and absolute continuity of finite Gaussian blocks -/
open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped ENNReal NNReal Topology RealInnerProductSpace symmDiff
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
noncomputable section
namespace DiskDet.GaussianDistance

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev block (n : ℕ) := Measure.pi (fun _ : Fin n => gaussianReal 0 1)

def pack {n : ℕ} : (Fin n → ℝ) ≃ᵐ Vec n :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toHomeomorph.toMeasurableEquiv

def std (n : ℕ) := (block n).map pack

instance (n : ℕ) : IsProbabilityMeasure (std n) :=
  Measure.isProbabilityMeasure_map pack.measurable.aemeasurable

theorem packed (n : ℕ) : MeasurePreserving pack (block n) (std n) :=
  ⟨pack.measurable,rfl⟩

theorem block_ac (n : ℕ) : block n ≪ volume := by
  change block n ≪ Measure.pi (fun _ : Fin n => (volume : Measure ℝ))
  induction n with
  | zero =>
    rw [block,Measure.pi_of_empty,Measure.pi_of_empty]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => gaussianReal 0 1)
      0).symm e
    have hv := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => (volume : Measure ℝ))
      0).symm e
    rw [block,← h.map_eq,← hv.map_eq]
    exact ((gaussianReal_absolutelyContinuous 0 one_ne_zero).prod ih).map e.symm.measurable

theorem std_ac (n : ℕ) : std n ≪ volume := by
  have he : (volume : Measure (Fin n → ℝ)).map pack = volume :=
    (PiLp.volume_preserving_toLp (Fin n)).map_eq
  rw [std,← he]
  exact (block_ac n).map pack.measurable

theorem block_rotation (n : ℕ) (t : ℝ) :
    MeasurePreserving (ContinuousLinearMap.rotation t) ((block n).prod (block n))
      ((block n).prod (block n)) := by
  let ν := gaussianReal 0 1
  have h : MeasurePreserving (ContinuousLinearMap.rotation t) (ν.prod ν) (ν.prod ν) :=
    ⟨(ContinuousLinearMap.rotation (E := ℝ) t).measurable,
      IsGaussian.map_rotation_eq_self (μ := ν) integral_id_gaussianReal t⟩
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  have hE := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _ => ν) (fun _ => ν)
  have hp := measurePreserving_pi (fun _ : Fin n => ν.prod ν) (fun _ => ν.prod ν)
    (f := fun _ => ContinuousLinearMap.rotation t) (fun _ => h)
  exact hE.comp (hp.comp (hE.symm e))

theorem rotate (n : ℕ) (t : ℝ) :
    MeasurePreserving (ContinuousLinearMap.rotation t) ((std n).prod (std n))
      ((std n).prod (std n)) := by
  have h := packed n
  have h' := h.symm pack
  exact (h.prod h).comp ((block_rotation n t).comp (h'.prod h'))

end DiskDet.GaussianDistance

