import DiskDet.RadialRecord
import DiskDet.CompactProbability
import Mathlib.MeasureTheory.Measure.Tight

/-! # Uniform coordinate bounds from the exact subcritical formula -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
noncomputable section
namespace DiskDet.Sobolev.Change

open ModeChange ModeChange.TranslationTail Chart.Barrier
open Chart.Barrier.Shift
attribute [local instance] boundarySecondCountable boundaryBorel

open DiskDet.WeakCompactness TopologicalSpace

theorem record_polish : PolishSpace Record := by
  letI := metrizableSpaceMetric (ProbabilityMeasure Boundary)
  letI : CompactSpace (ProbabilityMeasure Boundary) := probability_compact
  exact inferInstanceAs (PolishSpace ((ℕ → ℝ) × ProbabilityMeasure Boundary))

def expense (β : ℝ) :=
  momentCost (boundaryCharge β) (speed (boundaryCharge β) β) (power β)

theorem cost_limit {β : ℕ → ℝ} (h : Tendsto β atTop (𝓝 2)) :
    Tendsto (fun n => expense (β n)) atTop (𝓝 (expense 2)) := by
  have hc : ContinuousAt expense 2 := by
    unfold expense momentCost speed boundaryCharge power
    fun_prop (disch := norm_num)
  exact hc.tendsto.comp h

theorem coeff_cosh {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) 2) (j : ℕ) :
    (∫⁻ w, ENNReal.ofReal (Real.cosh (coeff j w)) ∂(radialRecord hβ).toMeasure) ≤
      ENNReal.ofReal (Real.exp (expense β)) := by
  have hζ := Complex.isPrimitiveRoot_exp 3 (by decide)
  have hn := hζ.norm'_eq_one (by decide)
  have hp := radial_charge_pos hβ
  have hs : 0 ≤ speed (boundaryCharge β) β :=
    div_nonneg (mul_nonneg hβ.1.le hp.le) (by norm_num)
  have d := (radial_formula hβ hζ).law
  have hj : 2*0 ≤ j := Nat.zero_le _
  have hh := (d.positive hn hp hs measurable_coeff hj).cosh_moment
    (d.negative hn hp hs measurable_coeff hj) (measurable_projection measurable_coeff 0)
    (measurable_coeff j) (F := fun _ => 1) measurable_const
  have h₁ : ((radialRecord hβ).toMeasure : Measure State) univ = 1 :=
    measure_univ (μ := (radialRecord hβ).toMeasure)
  simp only [mul_one,lintegral_const,one_mul] at hh
  exact hh.trans_eq ((congrArg (ENNReal.ofReal (Real.exp (expense β)) * ·) h₁).trans (mul_one _))

theorem coeff_square {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) 2) (j : ℕ) :
    (∫⁻ w, ENNReal.ofReal ((coeff j w)^2) ∂(radialRecord hβ).toMeasure) ≤
      2 * ENNReal.ofReal (Real.exp (expense β)) := by
  have h (w : State) : ENNReal.ofReal ((coeff j w)^2) ≤
      2 * ENNReal.ofReal (Real.cosh (coeff j w)) := by
    apply (ENNReal.ofReal_le_ofReal (square_le_two_cosh _)).trans
    rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  apply (lintegral_mono h).trans
  rw [lintegral_const_mul' _ _ (by finiteness)]
  exact mul_le_mul_left' (coeff_cosh hβ j) _

end DiskDet.Sobolev.Change

