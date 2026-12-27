import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact
import DiskDet.SobolevInjection
import DiskDet.DiskTorus
import DiskDet.SobolevBasis
import DiskDet.DirichletSpectrum

/-! # Fourier expansion and energy control for conformal area -/
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace ENNReal NNReal
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 135000
noncomputable section
namespace DiskDet.Sobolev.Spectral


open FourierTrace
open scoped ContDiff

abbrev Index := Freq ⊕ Freq

theorem disk_coefficients :
    ∃ (G : H0 →L[ℝ] TorusL2) (C : ℝ), 0 < C ∧
      (∀ x, ‖G x‖^2 = ‖toL2 x‖^2) ∧
      ∀ x (t : Finset Index), (∑ k ∈ t, splitWeight k * (splitCoeff k (G x))^2) ≤ C * ‖x‖^2 := by
  obtain ⟨C,hC,h⟩ := sobolev_bound
  obtain ⟨s,hs⟩ := into.rangeRestrict.exists_rightInverse_of_surjective into.range_rangeRestrict
  let R := LinearMap.range into
  have hi (x : R) : into (s x) = (x : H0) := congrArg Subtype.val (LinearMap.congr_fun hs x)
  have hr : DenseRange R.subtypeL := by
    apply dense_into.mono
    rintro _ ⟨x,rfl⟩
    exact ⟨into.rangeRestrict x,rfl⟩
  have hu : IsUniformInducing R.subtypeL := R.subtypeₗᵢ.isometry.isUniformInducing
  have hF (x : R) : ‖(transfer.comp s) x‖ ≤ Real.sqrt C * ‖x‖ := by
    rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul hC.le]
    apply Real.le_sqrt_of_sq_le
    have hb := h (s x)
    rw [hi] at hb
    rw [LinearMap.comp_apply,transfer_norm]
    exact le_trans ((le_add_of_nonneg_right (sq_nonneg _)).trans
      (le_add_of_nonneg_right (sq_nonneg _))) hb
  let G := ((transfer.comp s).mkContinuous (Real.sqrt C) hF).extend R.subtypeL hr hu
  have hG (x : R) : G x = transfer (s x) := ContinuousLinearMap.extend_eq _ _ _ _ x
  refine ⟨G,C,hC,?_,?_⟩
  · intro x
    refine hr.induction_on (p := fun u => ‖G u‖^2 = ‖toL2 u‖^2) x
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro v
    change ‖G v‖^2 = ‖toL2 v‖^2
    rw [hG,transfer_norm,← hi,toL2_into]
  · intro u t
    refine hr.induction_on (p := fun u =>
      (∑ k ∈ t, splitWeight k * (splitCoeff k (G u))^2) ≤ C * ‖u‖^2) u ?_ ?_
    · exact isClosed_le (continuous_finset_sum _ fun k _ => continuous_const.mul
        (((splitCoeff k).continuous.comp G.continuous).pow 2))
        (continuous_const.mul (continuous_norm.pow 2))
    · intro x
      change (∑ k ∈ t, splitWeight k * (splitCoeff k (G x))^2) ≤ C * ‖(x : H0)‖^2
      rw [hG,← hi]
      apply (split_bessel _ _ (transferred_derivatives (s x)) t).trans
      simp only [partials,transfer_norm,if_true,one_ne_zero,if_false]
      exact h (s x)

theorem weighted_coefficients {σ : ℂ → ℝ} (hσ : ContDiff ℝ ∞ σ) :
    ∃ (c : Index → H0 →ₗ[ℝ] ℝ) (C : ℝ), 0 < C ∧
      (∀ x, HasSum (fun k => (c k x)^2) (‖weighted hσ x‖^2)) ∧
      ∀ x (t : Finset Index), (∑ k ∈ t, splitWeight k * (c k x)^2) ≤ C * ‖x‖^2 := by
  obtain ⟨G,C,hC,he,hb⟩ := disk_coefficients
  let A := (multiplier hσ).op
  refine ⟨fun k => ((splitCoeff k).comp (G.comp A)).toLinearMap,C*(‖A‖^2+1),
    by positivity,fun x => ?_,fun x t => ?_⟩
  · have h := split_parseval (G (A x))
    rw [he] at h
    exact h
  · apply (hb (A x) t).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC.le
    have ht := pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm x) 2
    rw [mul_pow] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))

end DiskDet.Sobolev.Spectral

