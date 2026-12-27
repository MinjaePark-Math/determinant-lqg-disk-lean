import DiskDet.RetainedBound

/-! # Domination of the normalized sample law -/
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

def shiftedNorm (n : ℕ) (u : Vec (2*m)) (A : ℝ≥0∞) (z : Sample) := shifted d e n u z / A

theorem law_shift (n : ℕ) (u : Vec (2*m)) (A : ℝ≥0∞) :
    ((sampleLaw a.q P).withDensity (shiftedNorm d e n (0 : Vec (2*m)) A)).map
      ((harmonicHead d m).T u) =
    (sampleLaw a.q P).withDensity (jac d u * shiftedNorm d e n u A) := by
  let D := harmonicHead d m
  have he : shiftedNorm d e n (0 : Vec (2*m)) A = shiftedNorm d e n u A ∘ D.T u := by
    funext z
    change ENNReal.ofReal (value d e (firstModes n z.1) (D.w z - 0)) / A =
      ENNReal.ofReal (value d e (firstModes n z.1) (D.w (D.T u z) - u)) / A
    rw [D.shift,add_sub_cancel_right,sub_zero]
  have hm : Measurable (shiftedNorm d e n u A) := (shifted_meas d e n u).div_const _
  rw [he,← map_density_comp _ (D.mT u) hm,D.translate]
  exact (withDensity_mul _ (jac_meas d u) hm).symm

theorem norm_dom (n : ℕ) (u : Vec (2*m)) (A : ℝ≥0∞) :
    let μ := (sampleLaw a.q P).withDensity (shiftedNorm d e n (0 : Vec (2*m)) A)
    ENNReal.ofReal (lower a b r t u) • μ ≤
      μ.map ((harmonicHead d m).T u) + μ.map ((harmonicHead d m).T (-u)) := by
  dsimp only
  have hm : Measurable (shiftedNorm d e n u A) := (shifted_meas d e n u).div_const _
  rw [law_shift,law_shift,← withDensity_add_left (f := jac d u * shiftedNorm d e n u A) ((jac_meas d u).mul hm),
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_mono
  filter_upwards with z
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.mul_apply,shiftedNorm,div_eq_mul_inv,
    ← mul_assoc,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (zero_le _)
  rcases either_sign b ζ ((harmonicHead d m).w z) u with h|h
  · exact (pointwise d e n u z h).trans (le_add_right le_rfl)
  · have hn := pointwise d e n (-u) z (by simpa [Gaussian.energy] using h)
    rw [lower_neg] at hn
    exact hn.trans (le_add_left le_rfl)

theorem sample_dom (B : SmoothBasis) (n : ℕ) (u : Vec (2*m)) :
    let μ := ModeChange.tilted (diskData B d) (diskData B e) ζ (n,m)
    ENNReal.ofReal (lower a b r t u) • μ ≤
      μ.map ((harmonicHead d m).T u) + μ.map ((harmonicHead d m).T (-u)) := by
  have he : ModeChange.tilted (diskData B d) (diskData B e) ζ (n,m) =
      (sampleLaw a.q P).withDensity (shiftedNorm d e n (0 : Vec (2*m))
        (∫⁻ z, shifted d e n (0 : Vec (2*m)) z ∂sampleLaw a.q P)) := by
    apply congrArg (Measure.withDensity (sampleLaw a.q P))
    funext z
    simp only [shiftedNorm,shifted,sub_zero]
    rfl
  rw [he]
  exact norm_dom d e n u _

end Retained

end DiskDet.Sobolev.Change

