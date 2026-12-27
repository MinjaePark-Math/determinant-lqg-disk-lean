import DiskDet.SobolevBound
import DiskDet.TorusCharacter
import DiskDet.TorusTrace

/-! # Transfer of the smooth disk tests to the period-two square
The Haar normalization costs a factor 1/4 in area, so the torus
representative is multiplied by 2. This gives an L² isometry and the
factor 1/2 in the Fourier integral. -/
open MeasureTheory Complex Metric Filter UnitAddTorus
open scoped InnerProductSpace ContDiff ENNReal
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
namespace DiskDet.Sobolev
noncomputable section
open TorusCharacter FourierTrace
attribute [local instance] instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Torus := UnitAddTorus (Fin 2)

def point (t : Torus) : ℂ := (2:ℝ) • measurableEquivPi.symm (unwrap t)

theorem point_measurable : Measurable point :=
  (measurableEquivPi.symm.measurable.comp measurable_unwrap).const_smul (2:ℝ)

private theorem square_mem {p : Fin 2 → ℝ} (hp : (2:ℝ) • measurableEquivPi.symm p ∈ D) :
    p ∈ S := by
  have hh : ‖(2:ℝ) • measurableEquivPi.symm p‖ < 1 := by
    simpa [D, mem_ball] using hp
  have h₁ := (abs_re_le_norm _).trans_lt hh
  have h₂ := (abs_im_le_norm _).trans_lt hh
  simp only [Complex.real_smul, Complex.measurableEquivPi_symm_apply, add_re, add_im, ofReal_re, ofReal_im,
    mul_re, mul_im, I_re, I_im, mul_one, mul_zero, zero_add, add_zero, sub_zero] at h₁ h₂
  rw [abs_lt] at h₁ h₂
  intro i _
  fin_cases i <;> change _ ∈ Set.Ioc _ _ <;> constructor <;> norm_num <;> linarith

theorem point_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℂ → E) (hg : Continuous g) (hs : Function.support g ⊆ D) :
    (∫ t : Torus, g (point t)) = ((4 : ℝ)⁻¹) • (∫ z : ℂ, g z) := by
  let A := fun p : Fin 2 → ℝ => g ((2:ℝ) • measurableEquivPi.symm p)
  have hm : StronglyMeasurable A := hg.stronglyMeasurable.comp_measurable
    (measurableEquivPi.symm.measurable.const_smul (2:ℝ))
  calc
    _ = ∫ p in S, A p := by
      rw [← measurePreserving_unwrap.map_eq,
        integral_map measurable_unwrap.aemeasurable hm.aestronglyMeasurable]
      rfl
    _ = ∫ p, A p := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro p hp
      by_contra hn
      exact hp (square_mem (hs hn))
    _ = ∫ z : ℂ, g ((2:ℝ) • z) := by
      rw [← volume_preserving_equiv_pi.integral_comp' A]
      simp only [A, MeasurableEquiv.symm_apply_apply]
    _ = _ := by
      rw [Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ) g 2 (hR := by norm_num)]
      norm_num [Complex.finrank_real_complex]

def liftFun (f : Test) (t : Torus) : ℂ := 2 * (f.val (point t) : ℂ)

theorem lift_mem (f : Test) : MemLp (liftFun f) 2 volume := by
  have hm : Measurable (liftFun f) := measurable_const.mul
    (Complex.measurable_ofReal.comp ((smooth f).continuous.measurable.comp point_measurable))
  obtain ⟨M,hM⟩ := (compact f).exists_bound_of_continuous (smooth f).continuous
  apply MemLp.of_bound hm.aestronglyMeasurable (2*M)
  exact ae_of_all _ fun t => by
    rw [liftFun,norm_mul,norm_ofNat,Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hM _) (by norm_num)

def transfer : Test →ₗ[ℝ] TorusL2 where
  toFun f := (lift_mem f).toLp _
  map_add' f g := by
    refine (MemLp.toLp_congr (lift_mem (f+g)) ((lift_mem f).add (lift_mem g)) ?_).trans
      (MemLp.toLp_add _ _)
    exact ae_of_all _ (fun t => by simp [liftFun, mul_add])
  map_smul' a f := by
    refine (MemLp.toLp_congr (lift_mem (a • f)) ((lift_mem f).const_smul a) ?_).trans
      (MemLp.toLp_const_smul _ _)
    exact ae_of_all _ (fun t => by simp [liftFun,Complex.real_smul]; ring)

theorem transfer_ae (f : Test) : transfer f =ᵐ[volume] liftFun f := (lift_mem f).coeFn_toLp

theorem transfer_inner (f g : Test) :
    ⟪transfer f,transfer g⟫_ℝ = ⟪values f,values g⟫_ℝ := by
  have hi := point_integral (fun z => f.val z * g.val z)
    ((smooth f).continuous.mul (smooth g).continuous)
    (fun z hz => inside f (subset_tsupport _ (show f.val z ≠ 0 from
      fun he => hz (by simp [he]))))
  rw [L2.inner_def,L2.inner_def]
  calc
    _ = ∫ t : Torus, 4 * (f.val (point t) * g.val (point t)) := by
      apply integral_congr_ae
      filter_upwards [transfer_ae f,transfer_ae g] with t hf hg
      rw [hf,hg]
      simp [liftFun,Complex.mul_re]
      ring
    _ = ∫ z : ℂ, f.val z * g.val z := by
      rw [integral_const_mul,hi,smul_eq_mul]
      ring
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [values_ae f, values_ae g] with z hf hg
      rw [hf,hg]
      simp [RCLike.inner_apply,mul_comm]

theorem transfer_coeff (f : Test) (n : Freq) :
    mFourierCoeff (transfer f) n = (2:ℂ)⁻¹ * FourierIBP.coeff n f.val := by
  have hi := point_integral (fun z => FourierIBP.char n z * (f.val z : ℂ))
    (by unfold FourierIBP.char; have := (smooth f).continuous; fun_prop)
    (fun z hz => inside f (subset_tsupport _ (show f.val z ≠ 0 from
      fun he => hz (by simp [he]))))
  calc
    _ = ∫ t : Torus, (2:ℂ) * (FourierIBP.char n (point t) * (f.val (point t) : ℂ)) := by
      unfold mFourierCoeff
      apply integral_congr_ae
      filter_upwards [transfer_ae f] with t ht
      have he : mFourier (-n) t = FourierIBP.char n (point t) := by
        rw [← mFourier_char, point, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0),
          MeasurableEquiv.apply_symm_apply,wrap_unwrap]
      rw [ht,he,smul_eq_mul,liftFun]
      ring
    _ = _ := by
      rw [integral_const_mul,hi,Complex.real_smul,FourierIBP.coeff]
      push_cast
      ring

def partials (i : Fin 2) (f : Test) := transfer (dir (if i = 0 then 1 else I) f)

theorem transferred_derivatives (f : Test) : HasTorusDerivatives (transfer f) (fun i => partials i f) := by
  intro i n
  dsimp only [partials]
  rw [transfer_coeff, transfer_coeff]
  fin_cases i
  · have he := FourierIBP.coeff_re n f.val (smooth f) (compact f)
    change (2:ℂ)⁻¹ * FourierIBP.coeff n (fun z => fderiv ℝ f.val z 1) = _
    rw [he]
    exact mul_left_comm _ _ _
  · have he := FourierIBP.coeff_im n f.val (smooth f) (compact f)
    change (2:ℂ)⁻¹ * FourierIBP.coeff n (fun z => fderiv ℝ f.val z I) = _
    rw [he]
    exact mul_left_comm _ _ _

theorem transfer_norm (f : Test) : ‖transfer f‖ ^ 2 = ‖values f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, transfer_inner, real_inner_self_eq_norm_sq]

/-- Hilbert–Schmidt bound for *any* Dirichlet orthonormal family on the disk. -/
theorem disk_trace {ι : Type*} (u : ι → H0) (hu : Orthonormal ℝ u) :
    Summable fun j => ‖includeDual (u j)‖ ^ 2 := by
  obtain ⟨C,hC,h⟩ := sobolev_bound
  refine summable_torus_dense into dense_into transfer partials includeDual
    (fun f g => ?_) hC (fun f => ?_) transferred_derivatives u hu
  · rw [includeDual_apply,transfer_inner,toL2_into,toL2_into]
  · simp only [partials,transfer_norm, if_true, one_ne_zero, if_false]
    exact h f

theorem bulk_summable (e : ℕ → Test) (he : Orthonormal ℝ (into ∘ e)) :
    Summable fun j => ‖bulk e j‖ ^ 2 := by
  have h : ∀ j, ‖includeDual ((into ∘ e) j)‖ = ‖bulk e j‖ := by
    intro j
    change ‖innerSL ℝ (observe (toL2 (into (e j))))‖ = _
    rw [toL2_into]
    exact (InnerProductSpace.toDual ℝ H0).norm_map _
  simpa only [h] using disk_trace _ he

end
end DiskDet.Sobolev
