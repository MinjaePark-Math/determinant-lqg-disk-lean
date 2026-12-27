import DiskDet.DiameterPairing

/-! A horizontal integration by parts compares the semicircle trace
with the average on a thin strip to its right. -/
open Complex MeasureTheory InnerProductSpace Metric Filter Set
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace DiskDet.DiameterGreen
open Semicircle
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000


def strip (b : ℝ) := measurableEquivRealProd ⁻¹' box 0 b
theorem ms (b : ℝ) : MeasurableSet (strip b) :=
  measurableEquivRealProd.measurable measurableSet_Icc

variable {E : Type} [NormedAddCommGroup E]

theorem strip_mem (b : ℝ) {g : ℂ → E} (hg : Continuous g) :
    MemLp ((strip b).indicator g) 2 volume := by
  rw [memLp_indicator_iff_restrict (ms b), memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable]
  apply (hg.norm.pow 2).continuousOn.integrableOn_compact
  exact equivRealProdCLM.toHomeomorph.isClosedEmbedding.isCompact_preimage isCompact_Icc

def field (z : ℂ) := w z.im • (1:ℂ)
def ramp (b x : ℝ) := b⁻¹ * x - 1
def vecFn (b : ℝ) (z : ℂ) := (ramp b z.re) • field z
theorem cv (b : ℝ) : Continuous (vecFn b) := by
  have hf : Continuous field := (cw.comp continuous_im).smul continuous_const
  exact ((continuous_const.mul continuous_re).sub continuous_const).smul hf

def errorVec (b : ℝ) : Sobolev.Grad := (strip_mem b (cv b)).toLp _
def avgFn (b : ℝ) (z : ℂ) := b⁻¹ * w z.im
theorem ca (b : ℝ) : Continuous (avgFn b) := continuous_const.mul (cw.comp continuous_im)
def area (b : ℝ) : Sobolev.Plain := (strip_mem b (ca b)).toLp _

theorem area_test (b : ℝ) (u : Sobolev.Plain) {f : ℂ → ℝ}
    (hf : (u : ℂ → ℝ) =ᵐ[volume] f) :
    ⟪area b, u⟫_ℝ = ∫ p in box 0 b, b⁻¹ * w p.2 * f (plane p) := by
  rw [← volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    measurableEquivRealProd.measurableEmbedding, L2.inner_def,
    ← show strip b = measurableEquivRealProd ⁻¹' box 0 b from rfl, ← integral_indicator (ms b)]
  apply integral_congr_ae
  filter_upwards [(strip_mem b (ca b)).coeFn_toLp,hf] with z hz hu
  change ⟪(strip_mem b (ca b)).toLp _ z, u z⟫_ℝ = _
  rw [hz,hu]
  by_cases he : z ∈ strip b
  · rw [indicator_of_mem he, indicator_of_mem he, real_inner_comm, RCLike.inner_apply,
      show plane (measurableEquivRealProd z) = z from equivRealProdCLM.symm_apply_apply z]
    rfl
  · rw [indicator_of_notMem he, indicator_of_notMem he, inner_zero_left]

theorem error_test (b : ℝ) (t : Sobolev.Test) :
    ⟪errorVec b, Sobolev.gradients t⟫_ℝ =
      ∫ p in box 0 b, ramp b p.1 * (w p.2 * d 1 t.val (plane p)) := by
  rw [← volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    measurableEquivRealProd.measurableEmbedding, L2.inner_def,
    ← show strip b = measurableEquivRealProd ⁻¹' box 0 b from rfl, ← integral_indicator (ms b)]
  apply integral_congr_ae
  filter_upwards [(strip_mem b (cv b)).coeFn_toLp,(Sobolev.grad_mem t).coeFn_toLp] with z hz ht
  change ⟪(strip_mem b (cv b)).toLp _ z, (Sobolev.grad_mem t).toLp _ z⟫_ℝ = _
  rw [hz,ht]
  by_cases he : z ∈ strip b
  · rw [indicator_of_mem he, indicator_of_mem he, vecFn, field, real_inner_smul_left,
      real_inner_smul_left, real_inner_comm,
      show plane (measurableEquivRealProd z) = z from equivRealProdCLM.symm_apply_apply z]
    rw [show ⟪gradient t.val z, (1:ℂ)⟫_ℝ = d 1 t.val z from toDual_symm_apply]
    rfl
  · rw [indicator_of_notMem he, indicator_of_notMem he, inner_zero_left]

theorem by_parts {b : ℝ} (hb : 0 < b) (t : Sobolev.Test) (y : ℝ) :
    (∫ x : ℝ in Icc 0 b, b⁻¹ * w y * t.val (plane (x,y)) +
      ramp b x * (w y * d 1 t.val (plane (x,y)))) = w y * t.val (plane (0,y)) := by
  have h (x : ℝ) : HasDerivAt (fun u : ℝ => t.val (plane (u,y))) (d 1 t.val (plane (x,y))) x := by
    have h₁ : HasDerivAt (fun u : ℝ => plane (u,y)) 1 x :=
      plane.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
    exact (((Sobolev.smooth t).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x h₁)
  have hc : Continuous (d 1 t.val) :=
    ((Sobolev.smooth t).continuous_fderiv (by simp)).clm_apply continuous_const
  have hr (x : ℝ) : HasDerivAt (ramp b) b⁻¹ x := by
    simpa only [mul_one] using (((hasDerivAt_id' x).const_mul b⁻¹).sub_const 1)
  have H (x : ℝ) : HasDerivAt (fun u => ramp b u * (w y * t.val (plane (u,y))))
      (b⁻¹ * w y * t.val (plane (x,y)) + ramp b x * (w y * d 1 t.val (plane (x,y)))) x := by
    rw [mul_assoc b⁻¹]
    exact (hr x).mul ((h x).const_mul (w y))
  have ht := (Sobolev.smooth t).continuous
  have hu : Continuous (ramp b) := continuous_iff_continuousAt.mpr fun x => (hr x).continuousAt
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => H x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [ramp, hb.ne']

theorem strip_test {b : ℝ} (hb : 0 < b) (t : Sobolev.Test) :
    ⟪area b, Sobolev.values t⟫_ℝ + ⟪errorVec b, Sobolev.gradients t⟫_ℝ =
      ∫ y : ℝ in -1..1, w y * t.val (plane (0,y)) := by
  have hc : Continuous (d 1 t.val) :=
    ((Sobolev.smooth t).continuous_fderiv (by simp)).clm_apply continuous_const
  have ht := (Sobolev.smooth t).continuous
  have hu : Continuous (ramp b) := (continuous_const.mul continuous_id').sub continuous_const
  let f := fun p : ℝ × ℝ => b⁻¹ * w p.2 * t.val (plane p)
  let g := fun p : ℝ × ℝ => ramp b p.1 * (w p.2 * d 1 t.val (plane p))
  have hf : Continuous f := (continuous_const.mul (cw.comp continuous_snd)).mul (ht.comp plane.continuous)
  have hg : Continuous g := (hu.comp continuous_fst).mul ((cw.comp continuous_snd).mul (hc.comp plane.continuous))
  have hi : IntegrableOn (fun p : ℝ × ℝ => f p.swap + g p.swap) (Icc (-1:ℝ) 1 ×ˢ Icc 0 b)
      (volume.prod volume) :=
    ((hf.add hg).comp continuous_swap).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [area_test b _ (Sobolev.values_ae t), error_test]
  change (∫ p in box 0 b, f p ∂volume.prod volume) + (∫ p in box 0 b, g p ∂volume.prod volume) = _
  rw [box, ← integral_add hf.continuousOn.integrableOn_Icc hg.continuousOn.integrableOn_Icc,
    Icc_prod_eq, ← setIntegral_prod_swap _ _ _, setIntegral_prod _ hi,
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1), ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Icc fun y _ => by_parts hb t y

end DiskDet.DiameterGreen
