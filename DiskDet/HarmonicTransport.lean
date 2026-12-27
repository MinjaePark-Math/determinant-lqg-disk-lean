import DiskDet.ConformalKernel
import DiskDet.HarmonicCovariance

/-! # Transport of the centered harmonic Gaussian field

Finite linear observations of the recentered pullback have the original
laws. The omitted scalar is determined by the value at the preimage of zero.
-/

open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate
noncomputable section
namespace DiskDet.HarmonicMass
open HarmonicKernel
local notation "Pstd" => Loops.coordinateLaw 1

variable {u a z : ℂ} {ι : Type*} [Fintype ι]

theorem automorphism_interior (hu : ‖u‖ = 1) (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖automorphism u a z‖ < 1 := by
  have h : ‖1 - conj a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]
    ring
  have h₁ : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h₂ : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hlt : ‖z - a‖ < ‖1 - conj a * z‖ := by
    nlinarith [mul_pos h₁ h₂, norm_nonneg (z - a), norm_nonneg (1 - conj a * z)]
  rw [automorphism, norm_mul, hu, one_mul, norm_div]
  exact (div_lt_one ((norm_nonneg _).trans_lt hlt)).mpr hlt

def pullback (u a : ℂ) (x : ℕ → ℝ) (z : ℂ) :=
  field x (automorphism u a z) - field x (automorphism u a 0)

theorem omitted_scalar (u a : ℂ) (x : ℕ → ℝ) :
    field x (automorphism u a 0) = -pullback u a x a := by
  have he : automorphism u a a = 0 := by simp [automorphism]
  rw [pullback, he, field_zero, zero_sub, neg_neg]

/-- Equality of laws for arbitrary finite real linear combinations. -/
theorem pullback_linear_law (hu : ‖u‖ = 1) (ha : ‖a‖ < 1)
    (c : ι → ℝ) (z : ι → ℂ) (hz : ∀ i, ‖z i‖ < 1) :
    (Pstd).map (fun x => ∑ i, c i * pullback u a x (z i)) =
      (Pstd).map (fun x => ∑ i, c i * field x (z i)) := by
  let d : ι ⊕ ι → ℝ := Sum.elim c (fun i => -c i)
  let w : ι ⊕ ι → ℂ := Sum.elim (fun i => automorphism u a (z i))
    (fun _ => automorphism u a 0)
  have hw : ∀ i, ‖w i‖ < 1 := by
    rintro (i | i)
    · exact automorphism_interior hu ha (hz i)
    · exact automorphism_interior hu ha (by simp)
  have he (x : ℕ → ℝ) : (∑ i, c i * pullback u a x (z i)) =
      ∑ i, d i * field x (w i) := by
    simp only [Fintype.sum_sum_type, d, w, Sum.elim_inl, Sum.elim_inr, pullback, mul_add,
      Finset.sum_add_distrib, mul_neg, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  simp_rw [he]
  rw [field_linear_gaussian _ d w (fun i _ => hw i),
    field_linear_gaussian _ c z (fun i _ => hz i)]
  congr 2
  simp only [Fintype.sum_sum_type, d, w, Sum.elim_inl, Sum.elim_inr]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [← centered_kernel hu ha (hz i) (hz k)]
  ring

/-- The joint linear laws include the random scalar removed by centering. -/
theorem pullback_joint_linear_law (hu : ‖u‖ = 1) (ha : ‖a‖ < 1)
    (c : ι → ℝ) (z : ι → ℂ) (hz : ∀ i, ‖z i‖ < 1) (b : ℝ) :
    (Pstd).map (fun x => (∑ i, c i * pullback u a x (z i)) +
      b * field x (automorphism u a 0)) =
    (Pstd).map (fun x => (∑ i, c i * field x (z i)) - b * field x a) := by
  let d : ι ⊕ Unit → ℝ := Sum.elim c (fun _ => -b)
  let w : ι ⊕ Unit → ℂ := Sum.elim z (fun _ => a)
  have hw : ∀ i, ‖w i‖ < 1 := by
    rintro (i | i)
    · exact hz i
    · exact ha
  simp_rw [omitted_scalar u a]
  simpa only [d, w, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique,
    neg_mul, mul_neg, sub_eq_add_neg] using pullback_linear_law hu ha d w hw

/-- Equality of the full finite-dimensional joint laws. -/
theorem pullback_law (hu : ‖u‖ = 1) (ha : ‖a‖ < 1)
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ < 1) :
    (Pstd).map (fun x i => pullback u a x (z i)) =
      (Pstd).map (fun x i => field x (z i)) := by
  classical
  letI : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
  have hX : AEMeasurable (fun x i => pullback u a x (z i)) Pstd :=
    aemeasurable_pi_lambda _ fun i =>
      (point_memLp (automorphism_interior hu ha (hz i))).aemeasurable.sub
        (point_memLp (automorphism_interior hu ha (by simp : ‖(0 : ℂ)‖ < 1))).aemeasurable
  have hY : AEMeasurable (fun x i => field x (z i)) Pstd :=
    aemeasurable_pi_lambda _ fun i => (point_memLp (hz i)).aemeasurable
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    L.continuous.measurable.aemeasurable.map_map_of_aemeasurable hX,
    L.continuous.measurable.aemeasurable.map_map_of_aemeasurable hY]
  let e := fun i : ι => fun k : ι => if i = k then (1 : ℝ) else 0
  have he (v : ι → ℝ) : L v = ∑ i, L (e i) * v i := by
    have hv : ∑ i, v i • e i = v := by
      funext k
      simp [Finset.sum_apply, e, mul_ite]
    have hs := congrArg L hv
    rw [map_sum] at hs
    simpa only [map_smul, smul_eq_mul, mul_comm] using hs.symm
  have he' (Y : (ℕ → ℝ) → ι → ℝ) :
      L ∘ Y = fun x => ∑ i, L (e i) * Y x i := funext fun x => he _
  rw [he', he', pullback_linear_law hu ha _ _ hz]

/-- Full joint law with the removed value as an additional scalar. -/
theorem pullback_joint_law (hu : ‖u‖ = 1) (ha : ‖a‖ < 1)
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ < 1) :
    (Pstd).map (fun x => ((fun i => pullback u a x (z i)), field x (automorphism u a 0))) =
      (Pstd).map (fun x => ((fun i => field x (z i)), -field x a)) := by
  let w : ι ⊕ Unit → ℂ := Sum.elim z (fun _ => a)
  have hw : ∀ i, ‖w i‖ < 1 := by
    rintro (i | i)
    · exact hz i
    · exact ha
  let F (v : ι ⊕ Unit → ℝ) := ((fun i => v (.inl i)), -v (.inr ()))
  have hm : Measurable F := by unfold F; fun_prop
  have hX : AEMeasurable (fun x i => pullback u a x (w i)) Pstd :=
    aemeasurable_pi_lambda _ fun i =>
      (point_memLp (automorphism_interior hu ha (hw i))).aemeasurable.sub
        (point_memLp (automorphism_interior hu ha (by simp : ‖(0 : ℂ)‖ < 1))).aemeasurable
  have hY : AEMeasurable (fun x i => field x (w i)) Pstd :=
    aemeasurable_pi_lambda _ fun i => (point_memLp (hw i)).aemeasurable
  have h := congrArg (Measure.map F) (pullback_law hu ha w hw)
  rw [hm.aemeasurable.map_map_of_aemeasurable hX, hm.aemeasurable.map_map_of_aemeasurable hY] at h
  simp_rw [omitted_scalar u a]
  exact h

end DiskDet.HarmonicMass
