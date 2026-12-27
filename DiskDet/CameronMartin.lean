import DiskDet.SequenceLaw
import DiskDet.ShiftExtension
import DiskDet.Loops
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Finite energy shifts of the Gaussian Dirichlet coefficients used to recover the charge from a single loop. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace DiskDet.CameronMartin
open Gaussian

private theorem ratio_sq {q : ℝ} (hq : 0 < q) (a b x : ℝ) :
    ratio q q a b x ^ 2 = Real.exp (q^2 * (b-a)^2) * ratio q q a (2*b-a) x := by
  simp only [ratio, div_self hq.ne', one_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  push_cast
  ring

private theorem likelihood_sq {N : ℕ} {q : ℝ} (hq : 0 < q) (a b x : Fin N → ℝ) :
    likelihood q q a b x ^ 2 = Real.exp (q^2 * energy (b-a)) *
      likelihood q q a (fun i => 2*b i-a i) x := by
  unfold likelihood energy
  simp only [← Finset.prod_pow, ratio_sq hq, Finset.prod_mul_distrib, ← Real.exp_sum,
    Pi.sub_apply, Finset.mul_sum]

private theorem likelihood_pos {N : ℕ} {q : ℝ} (hq : 0 < q) (a b x : Fin N → ℝ) :
    0 < likelihood q q a b x := by
  rw [likelihood_formula, div_self hq.ne', one_pow, one_mul]
  exact Real.exp_pos _

/-- The second moment of the finite Gaussian translation density is the
exponential of the squared displacement in the precision norm. -/
theorem shift_density_secondMoment {N : ℕ} {q : ℝ} (hq : 0 < q) (a b : Fin N → ℝ) :
    ∫⁻ x, (ENNReal.ofReal (likelihood q q a b x))^2 ∂modes q a =
      ENNReal.ofReal (Real.exp (q^2 * energy (b-a))) := by
  simp_rw [← ENNReal.ofReal_pow (likelihood_pos hq a b _).le, likelihood_sq hq,
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [lintegral_const_mul'' _ (by unfold likelihood ratio; fun_prop), likelihood_mass hq hq, mul_one]

/-- A uniform event estimate from the translation density and Cauchy–Schwarz.
It also holds for the empty prefix. -/
theorem finite_shift_bound {N : ℕ} {q : ℝ} (hq : 0 < q) (a b : Fin N → ℝ)
    (A : Set (Fin N → ℝ)) (hA : MeasurableSet A) :
    (modes q b).real A ≤ Real.sqrt (Real.exp (q^2 * energy (b-a))) * Real.sqrt ((modes q a).real A) := by
  let F := fun x => ENNReal.ofReal (likelihood q q a b x)
  letI : IsProbabilityMeasure (modes q a) := by unfold modes; infer_instance
  have hF : Measurable F := by unfold F likelihood ratio; fun_prop
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq ((modes q a).restrict A)
    Real.HolderConjugate.two_two (f := F) (g := fun _ => 1) hF.aemeasurable measurable_const.aemeasurable
  have hsq : ∫⁻ x in A, (F x)^(2:ℝ) ∂modes q a ≤ ENNReal.ofReal (Real.exp (q^2 * energy (b-a))) := by
    rw [← shift_density_secondMoment hq a b]
    simp only [ENNReal.rpow_two, F]
    exact setLIntegral_le_lintegral _ _
  have hbound : modes q b A ≤ (ENNReal.ofReal (Real.exp (q^2 * energy (b-a))))^(1/2:ℝ) *
      (modes q a A)^(1/2:ℝ) := by
    rw [← weighted_modes hq hq a b, withDensity_apply _ hA]
    have h := hh.trans (mul_le_mul_right' (ENNReal.rpow_le_rpow hsq (by norm_num : (0:ℝ) ≤ 1/2)) _)
    simpa [F] using h
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))) hbound
  simpa only [Measure.real, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] using h

/-- Independent Gaussian coefficients with means prescribed at every index. -/
noncomputable def sequence (q : ℝ) (m : ℕ → ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun i => gaussianReal (m i) (variance q)

private instance (q : ℝ) (m : ℕ → ℝ) : IsProbabilityMeasure (sequence q m) := by
  unfold sequence; infer_instance

private theorem prefix_mass (q : ℝ) (m : ℕ → ℝ) (n : ℕ)
    {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) :
    (sequence q m).real (SequenceLaw.firstModes n ⁻¹' A) =
      (modes q (SequenceLaw.firstModes n m)).real A := by
  unfold Measure.real sequence
  rw [← SequenceLaw.gaussian_prefix_law, Measure.map_apply (SequenceLaw.measurable_firstModes n) hA]

/-- A square-summable change of the means gives an absolute continuity
bound on every event, with a constant independent of the observed cutoff. -/
theorem shift_event_bound {q : ℝ} (hq : 0 < q) (a b : ℕ → ℝ)
    (hs : Summable (fun j => (b j - a j)^2)) {A : Set (ℕ → ℝ)} (hA : MeasurableSet A) :
    (sequence q b).real A ≤ Real.sqrt (Real.exp (q^2 * ∑' j, (b j - a j)^2)) *
      Real.sqrt ((sequence q a).real A) := by
  apply ShiftExtension.bound_of_prefix_bound _ _ _ _ hA
  intro n S hS
  change (sequence q b).real (SequenceLaw.firstModes n ⁻¹' S) ≤
    _ * Real.sqrt ((sequence q a).real (SequenceLaw.firstModes n ⁻¹' S))
  rw [prefix_mass _ _ _ hS, prefix_mass _ _ _ hS]
  refine (finite_shift_bound hq _ _ _ hS).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  apply Real.sqrt_le_sqrt
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg q)
  change ∑ i : Fin n, (b i.val - a i.val)^2 ≤ _
  rw [Fin.sum_univ_eq_sum_range (fun i => (b i - a i)^2)]
  exact hs.sum_le_tsum (Finset.range n) (fun i _ => sq_nonneg (b i - a i))

private theorem sequence_ac {q : ℝ} (hq : 0 < q) (a b : ℕ → ℝ)
    (hs : Summable (fun j => (b j - a j)^2)) : sequence q b ≪ sequence q a := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hz
  have hb := shift_event_bound hq a b hs hA
  rw [(measureReal_eq_zero_iff (measure_ne_top _ _)).mpr hz, Real.sqrt_zero, mul_zero] at hb
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm hb measureReal_nonneg)

/-- Gaussian product laws at the same positive precision are equivalent under
every square-summable change of mean. -/
theorem sequence_equivalent {q : ℝ} (hq : 0 < q) (a b : ℕ → ℝ)
    (hs : Summable (fun j => (b j - a j)^2)) :
    (sequence q b ≪ sequence q a) ∧ (sequence q a ≪ sequence q b) := by
  exact ⟨sequence_ac hq a b hs, sequence_ac hq b a
    (hs.congr (fun j => by ring))⟩

/-- The Cameron–Martin equivalence directly on the standard coefficient law
used for the Gaussian field series. -/
theorem standard_shift_equivalent (h : ℕ → ℝ) (hs : Summable (fun i => h i ^ 2)) :
    let μ := Loops.coordinateLaw 1
    (μ.map (fun x : ℕ → ℝ => x + h) ≪ μ) ∧ (μ ≪ μ.map (fun x : ℕ → ℝ => x + h)) := by
  have hv : Gaussian.variance 1 = 1 := by ext; simp [Gaussian.variance]
  have hzero : Loops.coordinateLaw 1 = sequence 1 0 := by simp [Loops.coordinateLaw, sequence, hv]
  have hshift : (Loops.coordinateLaw 1).map (fun x : ℕ → ℝ => x + h) = sequence 1 h := by
    unfold Loops.coordinateLaw sequence
    change (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1).map (fun x i => x i + h i) = _
    rw [Measure.infinitePi_map_pi _ (f := fun i x => x + h i) (fun i => measurable_id.add_const _)]
    simp [gaussianReal_map_add_const, hv]
  dsimp only
  rw [hshift, hzero]
  exact sequence_equivalent zero_lt_one 0 h (by simpa using hs)

end DiskDet.CameronMartin
