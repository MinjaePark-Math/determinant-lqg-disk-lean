import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact
import DiskDet.SobolevInjection
import DiskDet.DiskTorus
import DiskDet.SobolevBasis

/-! # All summability exponents above one for the square frequencies -/
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace ENNReal NNReal
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 135000
noncomputable section
namespace DiskDet.Sobolev.Spectral


open FourierTrace

variable {p : ℝ}

theorem axis (hp : 1 < p) :
    Summable fun n : ℤ => (1 / (1 + |(n:ℝ)|))^p := by
  have hn : Summable (fun n : ℕ => (1 / (1 + (n:ℝ)))^p) := by
    apply Summable.of_norm_bounded_eventually (Real.summable_one_div_nat_rpow.mpr hp)
    filter_upwards [eventually_cofinite_ne (0:ℕ)] with n hn
    have hn' : 0 < n := Nat.pos_of_ne_zero hn
    have hpos : (0:ℝ) < n := by exact_mod_cast hn'
    rw [Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (1 / (1 + (n:ℝ)))^p),
      Real.div_rpow (by norm_num) (by positivity), Real.one_rpow]
    exact one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow hpos.le (by linarith) (by linarith))
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa using hn

theorem lattice (hp : 1 < p) : Summable (fun n => (1 / torusWeight n)^p) := by
  have hi : Function.Injective (fun n : Freq => (n 0,n 1)) := by
    intro m n h
    have h₁ : m 0 = n 0 := congrArg Prod.fst h
    have h₂ : m 1 = n 1 := congrArg Prod.snd h
    funext i
    fin_cases i <;> assumption
  have hs := (((axis hp).mul_of_nonneg (axis hp) (fun _ => by positivity)
    (fun _ => by positivity)).comp_injective hi).mul_left ((2:ℝ)^p)
  apply Summable.of_nonneg_of_le (fun n => by have := torusWeight_pos n; positivity) _ hs
  intro n
  change (1 / torusWeight n)^p ≤ (2:ℝ)^p *
    ((1 / (1 + |(n 0:ℝ)|))^p * (1 / (1 + |(n 1:ℝ)|))^p)
  rw [← Real.mul_rpow (by positivity) (by positivity),← Real.mul_rpow (by positivity) (by positivity),
    one_div_mul_one_div,← mul_div_assoc,mul_one]
  apply Real.rpow_le_rpow (by have := torusWeight_pos n; positivity) _ (by linarith)
  rw [div_le_div_iff₀ (torusWeight_pos n) (by positivity)]
  unfold torusWeight
  nlinarith [sq_nonneg (1-|(n 0:ℝ)|),sq_nonneg (1-|(n 1:ℝ)|),
    sq_nonneg (|(n 0:ℝ)|-|(n 1:ℝ)|),sq_abs (n 0:ℝ),sq_abs (n 1:ℝ)]

theorem frequencies (hp : 1 < p) : Summable (fun n => (1 / splitWeight n)^p) :=
  Summable.sum _ (lattice hp) (lattice hp)

end DiskDet.Sobolev.Spectral

