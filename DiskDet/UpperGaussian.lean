import DiskDet.UpperLiouville
import DiskDet.NeumannLaw

/-! Basis-independent covariance of the pinned field. The variance is
computed from the free-boundary Neumann law and the explicit Cayley offset. -/
open Complex MeasureTheory InnerProductSpace Metric Filter Set
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace DiskDet.Upper
open Sobolev Semicircle
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 110000


open ProbabilityTheory
open scoped NNReal
variable (B : SmoothBasis) (b : HilbertBasis ℕ ℝ Neumann.Energy)

def pinnedVariance (L : H0 →L[ℝ] ℝ) :=
  variance (fun x : ℝ => x) ((Neumann.law b).map L) - 2 * L oneImage * L cayleyDrift

theorem pinned_gaussian (L : H0 →L[ℝ] ℝ) :
    freeSource.map (L ∘ pinField B) = gaussianReal 0 (pinnedVariance b L).toNNReal := by
  obtain ⟨U,h⟩ := pin_pair B 0 one_pos L
  obtain ⟨v,hv,ev⟩ := h 1 0
  obtain ⟨w,hw,ew⟩ := h 1 (L oneImage)
  have hd : freeSource.map (diskSample B) = Neumann.law b :=
    (Neumann.free_boundary_split B b).2.1.map_eq
  have hU : variance (fun x : ℝ => x) ((Neumann.law b).map L) = U := by
    simp only [one_mul,zero_mul,add_zero] at hv
    rw [← hd,Measure.map_map L.measurable (show Measurable (diskSample B) from (sum_centeredLaw B).measurable),
      Function.comp_def,hv,variance_fun_id_gaussianReal]
    simpa using ev
  have hp : pinnedVariance b L = (w : ℝ) := by
    rw [pinnedVariance,hU,← DiameterGreen.drift_eq,ew,map_add,map_smul,smul_eq_mul,
      unitShift,unitCorrection,rebase_eq B 0 one_pos,fullVariance,harmonic_mean_square 0 one_pos]
    ring
  rw [hp,Real.toNNReal_coe,← hw]
  apply congrArg (Measure.map · freeSource)
  funext u
  simp only [Function.comp_apply,pinField,map_add,map_smul,smul_eq_mul,one_mul,mul_comm]

theorem pin_independent (C : SmoothBasis) :
    freeSource.map (pinField B) = freeSource.map (pinField C) := by
  obtain ⟨d⟩ := Neumann.exists_countable_basis
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,
    Measure.map_map L.measurable (measurable_pinField B),
    Measure.map_map L.measurable (measurable_pinField C),
    pinned_gaussian B d,pinned_gaussian C d]

theorem measurable_onUpper : Measurable onUpper :=
  measurable_pi_lambda _ fun t => (readTest (lowerTest t)).measurable

theorem upper_independent (C : SmoothBasis) : upperLaw B = upperLaw C := by
  change freeSource.map (onUpper ∘ pinField B) = freeSource.map (onUpper ∘ pinField C)
  rw [← Measure.map_map measurable_onUpper (measurable_pinField B),
    ← Measure.map_map measurable_onUpper (measurable_pinField C),pin_independent B C]

theorem liouville_independent (C : SmoothBasis) (q : ℝ) :
    liouville B q = liouville C q := by
  rw [liouville,liouville,upper_independent B C]

theorem finite_gaussian {m : ℕ} (a : Fin m → ℝ) (t : Fin m → TestH) :
    (upperLaw B).map (fun h => ∑ i, a i * h (t i)) =
      gaussianReal 0 (pinnedVariance b (∑ i, a i • readTest (lowerTest (t i)))).toNNReal := by
  have hm : Measurable (fun h : TestH → ℝ => ∑ i, a i * h (t i)) := by fun_prop
  rw [upperLaw,Measure.map_map hm (measurable_gff B),← pinned_gaussian B]
  apply congrArg (Measure.map · freeSource)
  funext u
  simp only [Function.comp_apply,gff,onUpper,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]

end DiskDet.Upper
