import DiskDet.RadialBiasRecord
import Mathlib.MeasureTheory.Integral.Pi

/-! # Products of exponential tests on independent arc points -/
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

namespace Star

def arcs (m : ℕ) : Measure (Fin m → Boundary) := Measure.pi (fun _ => arcLaw)

instance arcs_prob (m : ℕ) : IsProbabilityMeasure (arcs m) := by
  unfold arcs
  infer_instance

def E (t : ℝ) := ENNReal.ofReal (Real.exp t)

theorem E_add (s t : ℝ) : E (s+t) = E s * E t := by
  rw [E,E,E,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]

theorem E_mono {s t : ℝ} (h : s ≤ t) : E s ≤ E t :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h)

theorem E_cont : Continuous E := ENNReal.continuous_ofReal.comp Real.continuous_exp

theorem exp_product (m : ℕ) {f : Boundary → ℝ} (hf : Continuous f) :
    (∫⁻ z, E (∑ i, f (z i)) ∂arcs m) = (∫⁻ z, E (f z) ∂arcLaw)^m := by
  let g (z : Boundary) := Real.exp (f z)
  have hg : Continuous g := hf.rexp
  have h : Integrable g arcLaw :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm : Integrable (fun z : Fin m → Boundary => ∏ i, g (z i)) (arcs m) :=
    (show Continuous (fun z : Fin m → Boundary => ∏ i, g (z i)) by fun_prop
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp (z : Boundary) : 0 ≤ g z := (Real.exp_pos _).le
  have ht (z : Fin m → Boundary) : 0 ≤ ∏ i, g (z i) :=
    Finset.prod_nonneg fun _ _ => hp _
  simp_rw [E,Real.exp_sum]
  rw [← ofReal_integral_eq_lintegral_ofReal hm (ae_of_all _ ht),
    ← ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ hp),arcs,integral_fintype_prod_eq_pow,
    Fintype.card_fin,ENNReal.ofReal_pow (integral_nonneg hp)]

end Star

end Barrier

end Chart
end DiskDet.Sobolev

