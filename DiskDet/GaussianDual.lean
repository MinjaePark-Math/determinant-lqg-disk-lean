import DiskDet.GaussianBlocks

/-! # Dimension-independent exponential estimate for linear observations -/
open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped ENNReal NNReal Topology RealInnerProductSpace symmDiff
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
noncomputable section
namespace DiskDet.GaussianDistance

variable {n : ℕ}

theorem inner_exp (v : Vec n) :
    (∫ y, Real.exp ⟪v,y⟫ ∂std n) = Real.exp (‖v‖ ^ 2 / 2) := by
  rw [← (packed n).integral_comp' (fun y => Real.exp ⟪v,y⟫)]
  have he (x : Fin n → ℝ) : Real.exp ⟪v,pack x⟫ = ∏ i, Real.exp (v i * x i) := by
    rw [PiLp.inner_apply,Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    change x i * v i = v i * x i
    exact mul_comm _ _
  simp_rw [he]
  have h (i : Fin n) :
      (∫ x, Real.exp (v i * x) ∂gaussianReal 0 1) = Real.exp (‖v i‖ ^ 2 / 2) := by
    have hi := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (v i)
    simpa [mgf,Real.norm_eq_abs] using hi
  rw [block,integral_fintype_prod_eq_prod (fun i x => Real.exp (v i * x)),EuclideanSpace.norm_sq_eq,
    Finset.sum_div,Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ => h i

def ex (r : ℝ) := ENNReal.ofReal (Real.exp r)

theorem ex_meas : Measurable ex := Real.continuous_exp.measurable.ennreal_ofReal

theorem ex_mono {s t : ℝ} (h : s ≤ t) : ex s ≤ ex t :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h)

theorem dual_exp (F : Vec n →L[ℝ] ℝ) :
    (∫⁻ y, ex (F y) ∂std n) = ex (‖F‖ ^ 2 / 2) := by
  have h := inner_exp ((InnerProductSpace.toDual ℝ (Vec n)).symm F)
  simp only [InnerProductSpace.toDual_symm_apply,LinearIsometryEquiv.norm_map] at h
  have hi : Integrable (fun y => Real.exp (F y)) (std n) := by
    by_contra hn
    rw [integral_undef hn] at h
    exact (Real.exp_pos _).ne' h.symm
  unfold ex
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le),h]

theorem derivative_exp (t : ℝ) {f : Vec n → ℝ} (hf : LipschitzWith 1 f) (x : Vec n) :
    (∫⁻ y, ex (t * fderiv ℝ f x y) ∂std n) ≤ ex (t^2/2) := by
  have h := dual_exp (t • fderiv ℝ f x)
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,norm_smul] at h
  rw [h]
  apply ex_mono
  rw [mul_pow,Real.norm_eq_abs,sq_abs]
  have hnorm : ‖fderiv ℝ f x‖ ≤ 1 := by simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hf
  have he := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg t)]

end DiskDet.GaussianDistance

