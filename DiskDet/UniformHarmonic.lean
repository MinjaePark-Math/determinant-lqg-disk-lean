import DiskDet.UniformProjection
import DiskDet.ClusterWeighting

/-! # Uniform planar tail estimates as the boundary exponent tends to two -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
noncomputable section
namespace DiskDet.Sobolev.Change

open ModeChange ModeChange.TranslationTail Chart.Barrier
open Chart.Barrier.Shift
attribute [local instance] boundarySecondCountable boundaryBorel

namespace NearCritical
open SequenceLaw Gaussian Translation


open HarmonicMass Readout
open scoped Real

def harmonic (w : Record) := field id planeMode w.1
def trunc (m : ℕ) (w : Record) := partialSum planeMode (2*m) w.1

theorem trunc_cont (m : ℕ) : Continuous (trunc m) := by
  unfold trunc partialSum
  fun_prop

theorem error_meas (m : ℕ) :
    Measurable (fun w => ENNReal.ofReal (dist (harmonic w) (trunc m w) ^ 2)) := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  letI : SecondCountableTopology Plane := Lp.SecondCountableTopology
  letI : MeasurableSpace Plane := borel _
  letI : BorelSpace Plane := ⟨rfl⟩
  have hh : Measurable harmonic := (measurable_field id planeMode).comp measurable_fst
  exact ((hh.dist (trunc_cont m).measurable).pow_const 2).ennreal_ofReal

variable {ρ : ProbabilityMeasure Record} {q s r : ℝ} {ζ : ℂ}

theorem truncation_bound (d : Formula ρ.toMeasure ζ q s r) (hζ : ‖ζ‖ = 1)
    (hq : 0 < q) (hs : 0 ≤ s) (m : ℕ) :
    (∫⁻ w, ENNReal.ofReal (dist (harmonic w) (trunc m w) ^ 2) ∂ρ.toMeasure) ≤
      ENNReal.ofReal (4 * π * Real.exp (momentCost q s r) / (m + 1)) := by
  let x := fun k => coeff (2*k + 2*m)
  let y := fun k => coeff (2*k+1 + 2*m)
  have hx : ∀ k, Measurable (x k) := fun _ => measurable_coeff _
  have hy : ∀ k, Measurable (y k) := fun _ => measurable_coeff _
  have dp (j : ℕ) := d.law.positive hζ hq hs measurable_coeff
    (show 2*m ≤ j + 2*m by omega)
  have dn (j : ℕ) := d.law.negative hζ hq hs measurable_coeff
    (show 2*m ≤ j + 2*m by omega)
  have hb := harmonic_tail m hx hy
    (fun k => dp (2*k)) (fun k => dn (2*k))
    (fun k => dp (2*k+1)) (fun k => dn (2*k+1))
    (measurable_projection measurable_coeff m) (F := fun _ => 1) measurable_const
  have hu : (ρ.toMeasure : Measure State) univ = 1 := measure_univ (μ := ρ.toMeasure)
  simp only [mul_one,lintegral_const,one_mul] at hb
  replace hb := hb.trans_eq ((congrArg (ENNReal.ofReal (4 * π * Real.exp (momentCost q s r) / (m + 1)) * ·) hu).trans (mul_one _))
  refine le_trans (lintegral_mono_ae ?_) hb
  filter_upwards [(d.conditional_tail hζ hq hs m).1] with w hw
  have he : harmonic w = ∑' j, coeff j w • planeMode j := hw.tendsto_sum_nat.limUnder_eq
  rw [dist_eq_norm,he]
  exact (tail_parseval m coeff w hw).le

def bound (c ε : ℝ) (m : ℕ) :=
  ENNReal.ofReal (4 * π * Real.exp c / (m + 1)) / ENNReal.ofReal (ε ^ 2)

theorem bound_limit (c : ℝ) {ε : ℝ} (hε : 0 < ε) : Tendsto (bound c ε) atTop (𝓝 0) := by
  have h : Tendsto (fun m : ℕ => ENNReal.ofReal (4 * π * Real.exp c / (m + 1))) atTop (𝓝 0) :=
    tail_tendsto (b := c) (M := id) tendsto_id (fun _ => le_rfl)
  have hp := (ENNReal.ofReal_pos.mpr (pow_pos hε 2)).ne'
  simpa only [bound,div_eq_mul_inv,zero_mul] using ENNReal.Tendsto.mul_const
    (b := (ENNReal.ofReal (ε^2))⁻¹) h (Or.inr (ENNReal.inv_ne_top.mpr hp))

theorem probability_bound (d : Formula ρ.toMeasure ζ q s r) (hζ : ‖ζ‖ = 1)
    (hq : 0 < q) (hs : 0 ≤ s) {c : ℝ} (hc : momentCost q s r ≤ c)
    {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ρ.toMeasure {w | ε ≤ dist (harmonic w) (trunc m w)} ≤ bound c ε m := by
  have hp := (ENNReal.ofReal_pos.mpr (pow_pos hε 2)).ne'
  refine (measure_mono ?_).trans ((meas_ge_le_lintegral_div
    (μ := ρ.toMeasure) (error_meas m).aemeasurable hp ENNReal.ofReal_ne_top).trans ?_)
  · intro w hw
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.le (show ε ≤ dist _ _ from hw) 2)
  apply ENNReal.div_le_div_right
  apply (truncation_bound d hζ hq hs m).trans
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hc) (by positivity)) (by positivity))

end NearCritical

end DiskDet.Sobolev.Change

