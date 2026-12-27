import DiskDet.RetainedGaussian
import DiskDet.RetainedLaw

/-! # Lower bounds for the two perimeter corrections -/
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

def cost (a : Charges) (r : ℝ) (u : Vec (2*m)) := |r| * (rate a * boundaryNorm u)

theorem cost_neg (a : Charges) (r : ℝ) (u : Vec (2*m)) : cost a r (-u) = cost a r u := by
  rw [cost,cost,boundaryNorm_neg]

theorem raw_lower (z : Sample) (u : Vec (2*m)) :
    ENNReal.ofReal (Real.exp (-cost a r u)) ≤ (harmonicHead d m).R (z,-u) := by
  have h := harmonic_control d m z (-u) u
  have hz : (harmonicHead d m).R (z,0) = 1 := by
    change ENNReal.ofReal (perimeterPower (rate a) r (z.2,(0 : Vec (2*m)))) = 1
    simp [perimeterPower,evaluate,polynomial]
  rw [neg_add_cancel,hz] at h
  rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← mul_one (ENNReal.ofReal
    (Real.exp (cost a r u)))⁻¹, ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr
    (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top]
  exact h

def ratio (x : Vec (2*m)) := (harmonicHead e m).correction x / (harmonicHead d m).correction x

theorem ratio_pos (x : Vec (2*m)) : 0 < ratio d e x :=
  div_pos ((harmonicHead e m).correction_pos (harmonic_control e m) x)
    ((harmonicHead d m).correction_pos (harmonic_control d m) x)

theorem ratio_lower (x u : Vec (2*m)) :
    Real.exp (-cost a r u - cost b t u) * ratio d e x ≤ ratio d e (x-u) := by
  have h := (harmonicHead d m).log_bound (harmonic_control d m) x (-u)
  have k := (harmonicHead e m).log_bound (harmonic_control e m) (x-u) u
  rw [← sub_eq_add_neg,boundaryNorm_neg] at h
  rw [sub_add_cancel] at k
  have hp := (harmonicHead d m).correction_pos (harmonic_control d m)
  have hq := (harmonicHead e m).correction_pos (harmonic_control e m)
  rw [← Real.log_le_log_iff (mul_pos (Real.exp_pos _) (ratio_pos d e x)) (ratio_pos d e (x-u)),
    Real.log_mul (Real.exp_pos _).ne' (ratio_pos d e x).ne',Real.log_exp,
    ratio,ratio,Real.log_div (hq _).ne' (hp _).ne',Real.log_div (hq _).ne' (hp _).ne']
  unfold cost
  linarith

end Retained

end DiskDet.Sobolev.Change

