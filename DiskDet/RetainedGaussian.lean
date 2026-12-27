import DiskDet.DiskData

/-! # Gaussian likelihood under a common harmonic shift -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
noncomputable section
namespace DiskDet.Sobolev.Change

open ModeChange ModeChange.TranslationTail

namespace Retained
open SequenceLaw Gaussian Translation

variable {n k m : ℕ} {ζ : ℂ}

def exponent (a : Charges) (ζ : ℂ) (x u : Vec k) :=
  a.r^2 * ((∑ i, x i * u i) - Gaussian.energy u / 2) - rate a * marks ζ u

theorem energy_sub (x u : Vec k) :
    Gaussian.energy (x - u) = Gaussian.energy x - 2 * (∑ i, x i * u i) + Gaussian.energy u := by
  simp only [Gaussian.energy,Pi.sub_apply,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem marks_sub (x u : Vec k) : marks ζ (x-u) = marks ζ x - marks ζ u := by
  simp only [marks,polynomial,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  ring

theorem gaussian_shift (ζ : ℂ) (a b : Charges) (y : Vec n) (x u : Vec k) :
    Real.exp (exponent a ζ x u) * gaussianWeight ζ a b (y,x-u) =
      Real.exp (exponent b ζ x u) * gaussianWeight ζ a b (y,x) := by
  simp only [gaussianWeight,anomaly,← Real.exp_mul,← Real.exp_add,marks_sub,energy_sub,
    exponent,rate]
  congr 1
  ring

theorem gaussian_shift_density (hζ : IsPrimitiveRoot ζ 3) (a : Charges) (x u : Seq) :
    let v := firstModes (2*m) x
    let w := firstModes (2*m) u
    gaussianDensity a (v-w) / gaussianDensity a v = ENNReal.ofReal (Real.exp (exponent a ζ v w)) := by
  dsimp only
  rw [cameron_martin a hζ (s := rate a) rfl]
  have he (y : Seq) : TranslationTail.pairing (poly m y) (poly m u) =
      ∑ i, firstModes (2*m) y i * firstModes (2*m) u i := by
    rw [TranslationTail.pairing,poly,poly,HarmonicEnergy.polynomial_pairing,← Fin.sum_univ_eq_sum_range]
    rfl
  rw [he,he,poly_finite]
  simp only [exponent,Gaussian.energy,sq,markSum,marks]

theorem either_sign (b : Charges) (ζ : ℂ) (x u : Vec k) :
    -(b.r^2 * Gaussian.energy u / 2) ≤ exponent b ζ x u ∨
    -(b.r^2 * Gaussian.energy u / 2) ≤ exponent b ζ x (-u) := by
  have he : Gaussian.energy (-u) = Gaussian.energy u := by simp [Gaussian.energy]
  have hm : marks ζ (-u) = -marks ζ u := by simp [marks,polynomial]; ring
  simp only [exponent,he,hm,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
  by_cases h : -(b.r^2 * Gaussian.energy u / 2) ≤ exponent b ζ x u
  · exact Or.inl h
  · unfold exponent at h
    right
    linarith

end Retained

end DiskDet.Sobolev.Change
