import DiskDet.WeakQuotient

/-! # The reproducing kernel of the harmonic energy subspace -/
open MeasureTheory Complex Set Metric InnerProductSpace
open scoped RealInnerProductSpace ComplexConjugate ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 750000
noncomputable section
namespace DiskDet.Sobolev.Neumann
open HarmonicMass

open HarmonicKernel

theorem modeEmb_ortho : Orthonormal ℝ modeEmb := by
  rw [orthonormal_iff_ite]
  exact orthonormal_iff_ite.mp mode_ortho

theorem coefficient_energy_full (t : Test) (x : Energy) :
    coefficient t (observation x) = ⟪bulkEmb (into t), x⟫_ℝ := by
  have he : (coefficient t).comp observation = innerSL ℝ (bulkEmb (into t)) := by
    apply total_maps
    · intro u
      change coefficient t (observation (bulkEmb (into u))) = ⟪bulkEmb (into t),bulkEmb (into u)⟫_ℝ
      rw [observation_pinned.1,toL2_into,coefficient_bulk,real_inner_comm]
      rfl
    · intro j
      change coefficient t (observation (modeEmb j)) = ⟪bulkEmb (into t), modeEmb j⟫_ℝ
      rw [observation_pinned.2, (weakHarmonic_iff _).mp (weakHarmonic_mode j) t]
      exact (mode_bulk j (into t)).symm
  exact DFunLike.congr_fun he x

/-- Only the harmonic block survives for weakly harmonic observations. -/
theorem harmonic_expansion {x : Energy} (hx : WeakHarmonic (observation x)) :
    HasSum (fun j => ⟪modeEmb j,x⟫_ℝ • modeEmb j) x := by
  obtain ⟨B⟩ := has_smooth_basis
  let v := fun i => (basis B).repr x i • basis B i
  have hz : ∀ i ∉ range (Sum.inr : ℕ → ℕ ⊕ ℕ), v i = 0 := by
    rintro (i|i) hi
    · unfold v
      rw [HilbertBasis.repr_apply_apply,basis_inl,← coefficient_energy_full,
        (weakHarmonic_iff _).mp hx, zero_smul]
    · exact (hi (mem_range_self i)).elim
  have h := (Sum.inr_injective.hasSum_iff hz).mpr ((basis B).hasSum_repr x)
  simpa only [Function.comp_def,v,HilbertBasis.repr_apply_apply,basis_inr] using h

/-- The kernel vector is constructed in the same energy space as the GFF. -/
def kernel (a : D) : Energy := ∑' j, mode j a • modeEmb j

theorem kernel_sum (a : D) : HasSum (fun j => mode j a • modeEmb j) (kernel a) := by
  have ha := mem_ball_zero_iff.mp a.property
  have hs : Summable (fun j => ‖mode j a‖ ^ 2) := by
    simpa only [Real.norm_eq_abs,sq_abs,← sq] using (mode_covariance ha ha).summable
  have h : Summable (fun j => mode j a • modeEmb j) :=
    (modeEmb_ortho.orthogonalFamily.summable_iff_norm_sq_summable (fun j => mode j a)).mpr hs
  exact h.hasSum

theorem kernel_area (a : D) : (area (kernel a) : ℂ → ℝ) =ᵐ[volume]
    D.indicator (fun z => K z a) := by
  have h := (kernel_sum a).mapL area
  simp only [map_smul,area_mode] at h
  apply identify_series (fun j => mode j a) _ h
  intro z hz
  simpa only [mul_comm] using (mode_covariance (mem_ball_zero_iff.mp hz)
    (mem_ball_zero_iff.mp a.property)).tendsto_sum_nat

theorem kernel_represents (a : D) :
    Represents (observation (kernel a)) (fun z => K z a) := by
  rw [← observe_area,ContinuousLinearMap.comp_apply]
  exact represents_observe (kernel_area a)

theorem kernel_pairing (a b : D) : ⟪kernel a,kernel b⟫_ℝ = K a b := by
  have he (j : ℕ) : ⟪modeEmb j,kernel b⟫_ℝ = mode j b := by
    have h := (kernel_sum b).mapL (innerSL ℝ (modeEmb j))
    change HasSum (fun i => ⟪modeEmb j, mode i b • modeEmb i⟫_ℝ) ⟪modeEmb j,kernel b⟫_ℝ at h
    rw [← h.tsum_eq,tsum_eq_single j]
    · rw [real_inner_smul_right,orthonormal_iff_ite.mp modeEmb_ortho,if_pos rfl,mul_one]
    · intro i hi
      rw [real_inner_smul_right,orthonormal_iff_ite.mp modeEmb_ortho,
        if_neg (Ne.symm hi),mul_zero]
  have h := (kernel_sum a).mapL (innerSL ℝ (kernel b))
  change HasSum (fun i => ⟪kernel b,mode i a • modeEmb i⟫_ℝ) ⟪kernel b,kernel a⟫_ℝ at h
  have he' (j) : ⟪kernel b,modeEmb j⟫_ℝ = mode j b := (real_inner_comm _ _).trans (he j)
  rw [real_inner_comm (kernel a) (kernel b)] at h
  simp only [real_inner_smul_right,he'] at h
  exact h.unique (mode_covariance (mem_ball_zero_iff.mp a.property)
    (mem_ball_zero_iff.mp b.property))

theorem evaluation_series (a : D) (x : Energy) :
    HasSum (fun j => ⟪modeEmb j,x⟫_ℝ * mode j a) ⟪kernel a,x⟫_ℝ := by
  have h := (kernel_sum a).mapL (innerSL ℝ x)
  change HasSum (fun j => ⟪x,mode j a • modeEmb j⟫_ℝ) ⟪x,kernel a⟫_ℝ at h
  simpa only [real_inner_smul_right,real_inner_comm x,mul_comm] using h

theorem weighted_coordinates (x : Energy) :
    Summable (fun j => ⟪modeEmb j,x⟫_ℝ ^ 2 * ‖planeMode j‖ ^ 2) := by
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (plane_summable.mul_left (‖x‖^2))
    intro j
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    simpa only [modeEmb_ortho.norm_eq_one,one_mul,Real.norm_eq_abs] using
      (norm_inner_le_norm (𝕜 := ℝ) (modeEmb j) x)

theorem harmonic_representation {x : Energy} (hx : WeakHarmonic (observation x)) :
    Represents (observation x) (fun z => field (fun j => ⟪modeEmb j,x⟫_ℝ) z) := by
  have hs := weighted_coordinates x
  have h := (harmonic_expansion hx).mapL area
  simp only [map_smul,area_mode] at h
  rw [← observe_area,ContinuousLinearMap.comp_apply]
  apply represents_observe
  rw [← h.tsum_eq]
  exact field_plane hs

end DiskDet.Sobolev.Neumann
