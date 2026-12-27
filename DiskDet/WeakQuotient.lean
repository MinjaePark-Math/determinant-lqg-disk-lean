import DiskDet.BoundaryAverage

/-! # The weak Sobolev quotient and the Neumann law

Use the graph of the weak gradient in two area L² spaces, both
zero extended. The graph is uniquely determined by its value coordinate.
The kernel of the normalized gradient consists exactly of the constants.
-/
open MeasureTheory Complex Set Metric InnerProductSpace
open scoped RealInnerProductSpace ComplexConjugate ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 750000
noncomputable section
namespace DiskDet.Sobolev.Neumann
open HarmonicMass

open scoped Real

theorem WeakGrad.unique {f : Plain} {g k : Grad} (hg : WeakGrad f g)
    (hk : WeakGrad f k) (sg : g ∈ diskOnly ℂ) (sk : k ∈ diskOnly ℂ) : g = k := by
  have h := hg.sub hk
  rw [sub_self] at h
  have h₀ (t : Test) : (∫ z in D, (t.val z : ℂ) * (g-k) z) = 0 := by
    have ht := (weak_iff_integrals _ _).mp h t
    have hzero : (∫ z in D, ((0 : Plain) z : ℂ) * gradient t.val z) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 (volume : Measure ℂ))] with z hz
      simp
    rw [hzero,eq_comm,neg_eq_zero] at ht
    exact ht
  apply sub_eq_zero.mp
  apply diskOnly_zero ℂ ((diskOnly ℂ).sub_mem sg sk)
  rw [ae_restrict_iff' measurableSet_ball]
  letI : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hint : IntegrableOn (fun z => (g-k) z) D :=
    ((Lp.memLp (g-k)).restrict D).integrable (by norm_num)
  apply isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero hint.locallyIntegrableOn
  intro φ hφ _ hs
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)]
  · simp only [Complex.real_smul]
    exact h₀ ⟨φ,hφ,hs⟩
  · intro z hz
    rw [image_eq_zero_of_notMem_tsupport (fun he => hz (hs he)),zero_smul]

def graph : Submodule ℝ (Plain × Grad) where
  carrier := {p | p.1 ∈ diskOnly ℝ ∧ p.2 ∈ diskOnly ℂ ∧ WeakGrad p.1 p.2}
  zero_mem' := ⟨(diskOnly ℝ).zero_mem,(diskOnly ℂ).zero_mem,fun t => by simp⟩
  add_mem' := by
    rintro p q ⟨hf,hg,h⟩ ⟨hu,hv,k⟩
    refine ⟨(diskOnly ℝ).add_mem hf hu,(diskOnly ℂ).add_mem hg hv,?_⟩
    intro t
    change ⟪realVec (p.1 + q.1),gradients t⟫_ℂ =
      -⟪realVec (values t),p.2 + q.2⟫_ℂ
    rw [map_add,inner_add_left,inner_add_right,h t,k t]
    ring
  smul_mem' := by
    rintro a p ⟨hf,hg,h⟩
    exact ⟨(diskOnly ℝ).smul_mem a hf,(diskOnly ℂ).smul_mem a hg,h.scale a⟩

abbrev W12 := ↥graph

theorem first_injective : Function.Injective (fun u : W12 => u.val.1) := by
  intro x y h
  change x.val.1 = y.val.1 at h
  have hx := x.property.2.2
  rw [h] at hx
  exact Subtype.ext (Prod.ext h (hx.unique y.property.2.2 x.property.2.1 y.property.2.1))

def gradientClass : W12 →ₗ[ℝ] Energy where
  toFun u := ⟨factor • u.val.2,energySpace.smul_mem _ (u.property.2.2.energy u.property.2.1)⟩
  map_add' u v := Subtype.ext (smul_add factor u.val.2 v.val.2)
  map_smul' a u := Subtype.ext (smul_comm factor a u.val.2)

theorem gradientClass_deriv (u : W12) : derivMap (gradientClass u) = u.val.2 :=
  inv_smul_smul₀ factor_pos.ne' _

def pinnedPair (x : Energy) : W12 :=
  ⟨(area x,derivMap x), area_supported x,deriv_supported x,weak_area x⟩

theorem gradientClass_pinned (x : Energy) : gradientClass (pinnedPair x) = x :=
  Subtype.ext (smul_inv_smul₀ factor_pos.ne' x.val)

theorem gradientClass_surj : Function.Surjective gradientClass :=
  fun x => ⟨pinnedPair x,gradientClass_pinned x⟩

theorem area_of_class (u : W12) :
    area (gradientClass u) = u.val.1 - constValue (traceMean u.val.1 u.val.2) := by
  have h := u.property.2.2
  rw [← gradientClass_deriv u] at h
  rw [area_eq_pinned _ u.property.1 h, gradientClass_deriv]

theorem kernel_iff_constant (u : W12) :
    u ∈ LinearMap.ker gradientClass ↔ ∃ c : ℝ, u.val.1 = constValue c := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have he := area_of_class u
    rw [h,map_zero] at he
    exact ⟨_, sub_eq_zero.mp he.symm⟩
  · rintro ⟨c,h⟩
    have hu := u.property.2.2
    rw [h] at hu
    have hg := hu.unique (weak_const c) u.property.2.1 (diskOnly ℂ).zero_mem
    apply Subtype.ext
    change factor • u.val.2 = 0
    rw [hg,smul_zero]

/-- Quotient of the weak W¹,² graph by constants. -/
abbrev Classes := W12 ⧸ LinearMap.ker gradientClass

def quotientEquiv : Classes ≃ₗ[ℝ] Energy :=
  gradientClass.quotKerEquivOfSurjective gradientClass_surj

theorem quotient_apply (u : W12) : quotientEquiv (Submodule.Quotient.mk u) = gradientClass u :=
  LinearMap.quotKerEquivOfSurjective_apply_mk _ _ u

theorem class_eq_iff (u v : W12) :
    (Submodule.Quotient.mk u : Classes) = Submodule.Quotient.mk v ↔
      ∃ c : ℝ, u.val.1 - v.val.1 = constValue c := by
  rw [Submodule.Quotient.eq,kernel_iff_constant]
  rfl

/-- The energy of two weak Sobolev classes has the paper's factor 1/(2π). -/
theorem quotient_inner (u v : W12) :
    ⟪quotientEquiv (Submodule.Quotient.mk u),quotientEquiv (Submodule.Quotient.mk v)⟫_ℝ =
      (2 * π)⁻¹ * ∫ z in D, ⟪u.val.2 z,v.val.2 z⟫_ℝ := by
  rw [quotient_apply,quotient_apply]
  change ⟪factor • u.val.2,factor • v.val.2⟫_ℝ = _
  rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,factor,inv_pow,
    Real.sq_sqrt (by positivity),L2.inner_def,← integral_indicator measurableSet_ball]
  congr 1
  apply integral_congr_ae
  filter_upwards [u.property.2.1] with z hz
  by_cases h : z ∈ D
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h,hz h,inner_zero_left]

theorem quotient_observation (u : W12) :
    observation (quotientEquiv (Submodule.Quotient.mk u)) =
      observe (u.val.1 - constValue (traceMean u.val.1 u.val.2)) := by
  rw [quotient_apply, ← observe_area,ContinuousLinearMap.comp_apply, area_of_class]

end DiskDet.Sobolev.Neumann
