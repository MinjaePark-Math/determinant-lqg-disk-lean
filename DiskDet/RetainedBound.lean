import DiskDet.RetainedCorrection

/-! # Opposite harmonic shifts dominate the finite weight -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
noncomputable section
namespace DiskDet.Sobolev.Change

open ModeChange ModeChange.TranslationTail Chart.Barrier
open Chart.Barrier.Shift
attribute [local instance] boundarySecondCountable boundaryBorel

namespace Retained
open SequenceLaw Gaussian Translation

variable {a b : Charges} {P Q : Measure State} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ζ : ℂ} {r t : ℝ} (d : Admissible P a ζ r) (e : Admissible Q b ζ t) {m n : ℕ}

def lower (a b : Charges) (r t : ℝ) (u : Vec (2*m)) :=
  Real.exp (-(b.r^2 * Gaussian.energy u / 2) - 2*cost a r u - cost b t u)

theorem lower_neg (a b : Charges) (r t : ℝ) (u : Vec (2*m)) :
    lower a b r t (-u) = lower a b r t u := by
  simp [lower,cost_neg,Gaussian.energy]

def value (y : Vec n) (x : Vec (2*m)) := gaussianWeight ζ a b (y,x) * ratio d e x

theorem value_pos (y : Vec n) (x : Vec (2*m)) : 0 < value d e y x :=
  mul_pos (gaussianWeight_pos _ _ _ _) (ratio_pos d e x)

theorem good_shift (y : Vec n) (x u : Vec (2*m))
    (h : -(b.r^2 * Gaussian.energy u / 2) ≤ exponent b ζ x u) :
    lower a b r t u * value d e y x ≤
    Real.exp (exponent a ζ x u) * Real.exp (-cost a r u) * value d e y (x-u) := by
  calc
    _ ≤ Real.exp (exponent b ζ x u - 2*cost a r u - cost b t u) * value d e y x :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (value_pos d e y x).le
    _ = Real.exp (exponent a ζ x u) * Real.exp (-cost a r u) *
        (gaussianWeight ζ a b (y,x-u) * (Real.exp (-cost a r u - cost b t u)*ratio d e x)) := by
      rw [show exponent b ζ x u - 2*cost a r u - cost b t u =
        exponent b ζ x u + (-cost a r u) + (-cost a r u - cost b t u) by ring,
        Real.exp_add,Real.exp_add,value]
      linear_combination Real.exp (-cost a r u) * Real.exp (-cost a r u - cost b t u)
        * ratio d e x * (gaussian_shift ζ a b y x u).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ratio_lower d e x u)
        (gaussianWeight_pos _ _ _ _).le) (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le

def jac (u : Vec (2*m)) (z : Sample) :=
  let D := harmonicHead d m
  D.p (D.w z - u) / D.p (D.w z) * D.R (z,-u)

theorem jac_meas (u : Vec (2*m)) : Measurable (jac d u) := by
  let D := harmonicHead d m
  exact ((D.mp.comp (D.mw.sub measurable_const)).div (D.mp.comp D.mw)).mul
    (D.mR.comp (measurable_id.prodMk measurable_const))

def shifted (n : ℕ) (u : Vec (2*m)) (z : Sample) :=
  ENNReal.ofReal (value d e (firstModes n z.1) ((harmonicHead d m).w z - u))

theorem shifted_meas (n : ℕ) (u : Vec (2*m)) : Measurable (shifted d e n u) :=
  ((measurable_weight (N := n) ζ a b (harmonicHead d m).measurable_correction
    (harmonicHead e m).measurable_correction).comp
      (((measurable_firstModes n).comp measurable_fst).prodMk
        ((harmonicHead d m).mw.sub measurable_const))).ennreal_ofReal

theorem pointwise (n : ℕ) (u : Vec (2*m)) (z : Sample)
    (h : -(b.r^2 * Gaussian.energy u / 2) ≤ exponent b ζ ((harmonicHead d m).w z) u) :
    ENNReal.ofReal (lower a b r t u) * shifted d e n (0 : Vec (2*m)) z ≤
      jac d u z * shifted d e n u z := by
  have he := gaussian_shift_density (m := m) d.hζ a z.2.1 (TranslationTail.extend u)
  dsimp only at he
  rw [first_extend] at he
  change (harmonicHead d m).p ((harmonicHead d m).w z - u) /
    (harmonicHead d m).p ((harmonicHead d m).w z) = _ at he
  simp only [shifted,sub_zero,jac,he]
  rw [← ENNReal.ofReal_mul (show 0 ≤ lower a b r t u from (Real.exp_pos _).le)]
  apply le_trans (ENNReal.ofReal_le_ofReal (good_shift d e _ _ u h))
  rw [ENNReal.ofReal_mul (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le,
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (raw_lower d z u) (zero_le _)) (zero_le _)

end Retained

end DiskDet.Sobolev.Change

