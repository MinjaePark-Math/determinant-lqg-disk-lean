import DiskDet.CurlFree

/-! # Existence of weak potentials for the full Neumann energy space -/
open MeasureTheory Complex Set Metric InnerProductSpace
open scoped RealInnerProductSpace ComplexConjugate ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 750000
noncomputable section
namespace DiskDet.Sobolev.Neumann
open HarmonicMass


private theorem test_parts {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (t : Test) (v : ℂ) :
    (∫ z in D, f z * fderiv ℝ t.val z v) = -(∫ z in D, t.val z * fderiv ℝ f z v) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simp_rw [mul_comm (t.val _) (fderiv ℝ f _ _)]
    apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    · exact (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).mul
        (smooth t).continuous).integrable_of_hasCompactSupport (compact t).mul_left
    · exact (hf.continuous.mul (((smooth t).continuous_fderiv (by simp)).clm_apply
        continuous_const)).integrable_of_hasCompactSupport ((compact t).fderiv_apply ℝ v).mul_left
    · exact (hf.continuous.mul (smooth t).continuous).integrable_of_hasCompactSupport
        (compact t).mul_left
    · exact hf.differentiable (by simp)
    · exact (smooth t).differentiable (by simp)
  · intro z hz
    rw [image_eq_zero_of_notMem_tsupport (fun he => hz (inside t he)),zero_mul]
  · intro z hz
    simp [fderiv_of_notMem_tsupport ℝ (fun h => hz (inside t h))]

theorem weak_smooth (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) :
    WeakGrad (plane f hf.continuous) (diskGrad f hf) := by
  rw [weak_iff_integrals]
  intro t
  have h₁ : (∫ z in D, (plane f hf.continuous z : ℂ) * gradient t.val z) =
      ∫ z in D, (f z : ℂ) * gradient t.val z := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (plane_ae f hf.continuous)] with z hz he
    rw [he,indicator_of_mem hz]
  have h₂ : (∫ z in D, (t.val z : ℂ) * diskGrad f hf z) =
      ∫ z in D, (t.val z : ℂ) * gradient f z := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae (diskGrad_ae hf)]
      with z hz he
    rw [he,indicator_of_mem hz]
  have hint {u v : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
      IntegrableOn (fun z => (u z : ℂ) * gradient v z) D :=
    (((Complex.continuous_ofReal.comp hu.continuous).mul (grad_cont hv)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℂ) 1)).mono_set ball_subset_closedBall
  have hl := hint hf (smooth t)
  have hr := hint (smooth t) hf
  rw [h₁,h₂]
  apply Complex.ext
  · rw [neg_re,← RCLike.re_to_complex,← RCLike.re_to_complex,← integral_re hl,← integral_re hr]
    simpa [gradient_complex,Complex.mul_re,Complex.mul_im] using test_parts hf t 1
  · rw [neg_im,← RCLike.im_to_complex,← RCLike.im_to_complex,← integral_im hl,← integral_im hr]
    simpa [gradient_complex,Complex.mul_re,Complex.mul_im] using test_parts hf t I

/-- The ordinary gradient of an energy vector. -/
def derivMap : Energy →L[ℝ] Grad := factor⁻¹ • energySpace.subtypeL

def ofSmooth (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) : Energy :=
  ⟨factor • diskGrad f hf,energySpace.smul_mem _ (smooth_mem hf)⟩

theorem deriv_smooth (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) :
    derivMap (ofSmooth f hf) = diskGrad f hf := inv_smul_smul₀ factor_pos.ne' _

theorem ofSmooth_test (t : Test) : ofSmooth t.val (smooth t) = bulkEmb (into t) := by
  apply Subtype.ext
  change factor • diskGrad t.val (smooth t) = factor • gradients t
  rw [diskGrad_test]

theorem ofSmooth_mode (j : ℕ) :
    ofSmooth (mode j) (HarmonicMoments.harmonic_smooth j) = modeEmb j := rfl

theorem area_test (t : Test) : area (bulkEmb (into t)) = plane t.val (smooth t).continuous := by
  rw [area_bulk,toL2_into,plane_values]

theorem area_supported (x : Energy) : area x ∈ diskOnly ℝ := by
  obtain ⟨B⟩ := has_smooth_basis
  have he (j) : area (basis B j) ∈ diskOnly ℝ := by
    cases j with
    | inl i => rw [basis_inl,area_test]; exact plane_support _ _
    | inr j => rw [basis_inr,area_mode]; exact plane_support _ _
  apply (diskOnly_closed ℝ).mem_of_tendsto ((basis B).hasSum_repr x |>.mapL area)
  apply Filter.Eventually.of_forall
  intro s
  exact (diskOnly ℝ).sum_mem fun i _ => by rw [map_smul]; exact (diskOnly ℝ).smul_mem _ (he i)

theorem deriv_supported (x : Energy) : derivMap x ∈ diskOnly ℂ :=
  (diskOnly ℂ).smul_mem factor⁻¹ (energy_support x.property)

theorem weak_area (x : Energy) : WeakGrad (area x) (derivMap x) := by
  intro t
  let a := (((innerSL ℂ (gradients t)).restrictScalars ℝ).comp (realVec.comp area))
  let A := conjCLE.toContinuousLinearMap.comp a
  let C := -(((innerSL ℂ (realVec (values t))).restrictScalars ℝ).comp derivMap)
  have hA (y : Energy) : A y = ⟪realVec (area y), gradients t⟫_ℂ :=
    inner_conj_symm (𝕜 := ℂ) (realVec (area y)) (gradients t)
  have hC (y : Energy) : C y = -⟪realVec (values t),derivMap y⟫_ℂ := rfl
  have h : A = C := by
    apply total_maps
    · intro u
      rw [hA,hC,area_test,← ofSmooth_test,deriv_smooth]
      exact weak_smooth _ _ t
    · intro j
      rw [hA,hC,area_mode,← ofSmooth_mode,deriv_smooth]
      exact weak_smooth _ _ t
  rw [← hA,← hC,h]

theorem energy_iff_gradient (g : Grad) :
    g ∈ energySpace ↔ g ∈ diskOnly ℂ ∧ ∃ f ∈ diskOnly ℝ, WeakGrad f g := by
  constructor
  · intro hg
    let x : Energy := ⟨factor • g,energySpace.smul_mem _ hg⟩
    have he : derivMap x = g := inv_smul_smul₀ factor_pos.ne' _
    exact ⟨energy_support hg, area x, area_supported x, he ▸ weak_area x⟩
  · rintro ⟨hs,f,_,h⟩
    exact h.energy hs

end DiskDet.Sobolev.Neumann
