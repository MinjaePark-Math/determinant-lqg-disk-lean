import DiskDet.DiskSupport
import DiskDet.NeumannArea

/-! # Distributional gradients in the disk

A single complex equality encodes the two real integration by parts
identities against compact smooth tests. Values and gradients in this
file are unscaled. The normalizing factor is applied in the energy map.
-/
open MeasureTheory Complex Set Metric InnerProductSpace
open scoped RealInnerProductSpace ComplexConjugate ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 750000
noncomputable section
namespace DiskDet.Sobolev.Neumann
open HarmonicMass


def realVec : Plain →L[ℝ] Grad := ofRealCLM.compLpL 2 volume

theorem realVec_ae (u : Plain) : (realVec u : ℂ → ℂ) =ᵐ[volume] fun z => (u z : ℂ) :=
  ofRealCLM.coeFn_compLpL u

theorem realVec_inner (u v : Plain) : ⟪realVec u,realVec v⟫_ℂ = (⟪u,v⟫_ℝ : ℂ) := by
  rw [L2.inner_def,L2.inner_def, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [realVec_ae u,realVec_ae v] with z h k
  rw [h,k]
  simp [RCLike.inner_apply]

/-- The weak gradient on the open disk, with no boundary condition.
Both fields are read only on the disk. -/
def WeakGrad (f : Plain) (g : Grad) : Prop :=
  ∀ t : Test, ⟪realVec f,gradients t⟫_ℂ = -⟪realVec (values t),g⟫_ℂ

theorem components (t : Test) : gradients t =
    realVec (values (dir 1 t)) + I • realVec (values (dir I t)) := by
  apply Lp.ext
  filter_upwards [(grad_mem t).coeFn_toLp,
    Lp.coeFn_add (realVec (values (dir 1 t))) (I • realVec (values (dir I t))),
    realVec_ae (values (dir 1 t)),realVec_ae (values (dir I t)),
    Lp.coeFn_smul I (realVec (values (dir I t))),values_ae (dir 1 t),values_ae (dir I t)]
    with z h ha h₁ h₂ hs h₃ h₄
  change gradients t z = _ at h
  rw [h,ha,Pi.add_apply,hs,Pi.smul_apply,h₁,h₂,h₃,h₄,smul_eq_mul]
  exact gradient_complex t.val z

theorem swap_dir (v w : ℂ) (t : Test) : dir v (dir w t) = dir w (dir v t) := by
  apply Subtype.ext
  funext z
  have hd := ((smooth t).fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have he (a b : ℂ) : (dir a (dir b t)).val z = fderiv ℝ (fderiv ℝ t.val) z a b := by
    change fderiv ℝ (fun x => fderiv ℝ t.val x b) z a = _
    rw [fderiv_clm_apply (hd z) (differentiableAt_const (c := b))]
    simp
  rw [he,he,((smooth t).contDiffAt (x := z) |>.isSymmSndFDerivAt
    (by simp; exact WithTop.coe_le_coe.mpr le_top)).eq v w]

theorem WeakGrad.curl {f : Plain} {g : Grad} (h : WeakGrad f g) (t : Test) :
    (⟪gradients t,g⟫_ℂ).im = 0 := by
  rw [components t, inner_add_left, inner_smul_left, conj_I,
    ← neg_neg (⟪realVec (values (dir 1 t)),g⟫_ℂ),
    ← neg_neg (⟪realVec (values (dir I t)),g⟫_ℂ),
    ← h (dir 1 t), ← h (dir I t), components (dir 1 t), components (dir I t)]
  simp only [inner_add_right, inner_smul_right, realVec_inner, swap_dir I 1 t]
  simp [Complex.mul_re, Complex.mul_im]

theorem WeakGrad.sub {f u : Plain} {g v : Grad} (hf : WeakGrad f g) (hu : WeakGrad u v) :
    WeakGrad (f-u) (g-v) := by
  intro t
  rw [map_sub,inner_sub_left,inner_sub_right,hf,hu]
  ring

theorem WeakGrad.scale {f : Plain} {g : Grad} (hf : WeakGrad f g) (r : ℝ) :
    WeakGrad (r • f) (r • g) := by
  intro t
  rw [map_smul, ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left,
    inner_smul_right, conj_ofReal, hf, mul_neg]

theorem weak_iff_integrals (f : Plain) (g : Grad) : WeakGrad f g ↔
    ∀ t : Test, (∫ z in D, (f z : ℂ) * gradient t.val z) =
      -(∫ z in D, (t.val z : ℂ) * g z) := by
  unfold WeakGrad
  apply forall_congr'
  intro t
  have h₁ : ⟪realVec f,gradients t⟫_ℂ = ∫ z in D, (f z : ℂ) * gradient t.val z := by
    rw [L2.inner_def, ← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards [realVec_ae f,(grad_mem t).coeFn_toLp] with z hf ht
    change gradients t z = _ at ht
    rw [hf,ht,RCLike.inner_apply,conj_ofReal]
    by_cases hz : z ∈ D
    · rw [indicator_of_mem hz,mul_comm]
    · rw [indicator_of_notMem hz,gradient,
        fderiv_of_notMem_tsupport ℝ (fun he => hz (inside t he)),map_zero,zero_mul]
  have h₂ : ⟪realVec (values t),g⟫_ℂ = ∫ z in D, (t.val z : ℂ) * g z := by
    rw [L2.inner_def, ← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards [realVec_ae (values t),values_ae t] with z h k
    rw [h,k,RCLike.inner_apply,conj_ofReal]
    by_cases hz : z ∈ D
    · rw [indicator_of_mem hz,mul_comm]
    · rw [indicator_of_notMem hz,image_eq_zero_of_notMem_tsupport
        (fun he => hz (inside t he)),ofReal_zero,mul_zero]
  rw [h₁,h₂]

end DiskDet.Sobolev.Neumann
