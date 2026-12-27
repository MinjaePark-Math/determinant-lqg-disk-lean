import DiskDet.CayleyKernel
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! Green's formula across the diameter for the correction in Lemma B.1.
We use the mathematical Laplacian, so the paper's operator is -Δ. -/
open Complex MeasureTheory InnerProductSpace Metric Filter Set
open scoped Topology
noncomputable section
namespace DiskDet.DiameterGreen
set_option maxHeartbeats 600000

abbrev plane := equivRealProdCLM.symm
abbrev d (v : ℂ) (u : ℂ → ℝ) (z : ℂ) := fderiv ℝ u z v
def flux (h t : ℂ → ℝ) (v z : ℂ) := t z * d v h z - h z * d v t z
def box (a b : ℝ) := Icc (a, (-1 : ℝ)) (b, (1 : ℝ))

variable {h t : ℂ → ℝ} {z : ℂ}

private theorem dd (hh : ContDiffAt ℝ 2 h z) (v : ℂ) :
    DifferentiableAt ℝ (d v h) z :=
  ((hh.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
    (by norm_num)

private theorem lap (hh : ContDiffAt ℝ 2 h z) :
    (Δ h) z = d 1 (d 1 h) z + d I (d I h) z := by
  have H (v : ℂ) : d v (d v h) z = fderiv ℝ (fderiv ℝ h) z v v := by
    unfold d
    rw [fderiv_clm_apply ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)) (differentiableAt_const (c := v))]
    simp
  simp [H, laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply]

theorem fd (hh : ContDiffAt ℝ 2 h z) (ht : ContDiffAt ℝ 2 t z) (v : ℂ) :
    DifferentiableAt ℝ (flux h t v) z :=
  (((ht.differentiableAt (by norm_num)).mul (dd hh v)).sub
    ((hh.differentiableAt (by norm_num)).mul (dd ht v)))

private theorem div (hh : HarmonicAt h z) (ht : ContDiffAt ℝ 2 t z) :
    d 1 (flux h t 1) z + d I (flux h t I) z = h z * (-(Δ t) z) := by
  have H (v : ℂ) : d v (flux h t v) z =
      t z * d v (d v h) z - h z * d v (d v t) z := by
    have a := hh.1.differentiableAt (by norm_num)
    have b := ht.differentiableAt (by norm_num)
    unfold flux
    rw [d, fderiv_fun_sub (b.fun_mul (dd hh.1 v)) (a.fun_mul (dd ht v)),
      fderiv_fun_mul b (dd hh.1 v), fderiv_fun_mul a (dd ht v)]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, d]
    ring
  have hl : (Δ h) z = 0 := hh.2.eq_of_nhds
  rw [lap hh.1] at hl
  rw [H, H, lap ht]
  unfold d at *
  linear_combination t z * hl

theorem continuous_lap (ht : ContDiff ℝ 2 t) : Continuous (Δ t) := by
  have H (v : ℂ) : Continuous (d v (d v t)) :=
    ((((ht.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiff_const (c := v))).fderiv_right (m := 0) (by norm_num)).continuous.clm_apply
      continuous_const)
  exact (show Δ t = fun z => d 1 (d 1 t) z + d I (d I t) z from
    funext fun z => lap ht.contDiffAt).symm ▸ (H 1).add (H I)

theorem rectangle {a b : ℝ} (hab : a ≤ b)
    (hh : ∀ p ∈ box a b, HarmonicAt h (plane p))
    (ht : ContDiff ℝ 2 t) (hs : tsupport t ⊆ ball 0 1) :
    (∫ p in box a b, h (plane p) * (-(Δ t) (plane p))) =
      (∫ y : ℝ in -1..1, flux h t 1 (plane (b,y))) -
      ∫ y : ℝ in -1..1, flux h t 1 (plane (a,y)) := by
  let F (v : ℂ) := flux h t v ∘ plane
  have hd (v) (p) (hp : p ∈ box a b) : DifferentiableAt ℝ (F v) p :=
    (fd (hh p hp).1 ht.contDiffAt v).comp p (plane.differentiableAt)
  have hc (v) : ContinuousOn (F v) (box a b) :=
    fun p hp => (hd v p hp).continuousAt.continuousWithinAt
  have hi (v) (p) (hp : p ∈ Ioo a b ×ˢ Ioo (-1:ℝ) 1 \ ∅) :
      HasFDerivAt (F v) (fderiv ℝ (F v) p) p :=
    (hd v p ⟨⟨hp.1.1.1.le,hp.1.2.1.le⟩,⟨hp.1.1.2.le,hp.1.2.2.le⟩⟩).hasFDerivAt
  have hdv : EqOn (fun p => fderiv ℝ (F 1) p (1,0) + fderiv ℝ (F I) p (0,1))
      (fun p => h (plane p) * (-(Δ t) (plane p))) (box a b) := by
    intro p hp
    dsimp only [F]
    rw [fderiv_comp p (fd (hh p hp).1 ht.contDiffAt _) plane.differentiableAt,
      fderiv_comp p (fd (hh p hp).1 ht.contDiffAt _) plane.differentiableAt,
      ContinuousLinearEquiv.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    exact div (hh p hp) ht.contDiffAt
  have Hc : ContinuousOn (fun p => h (plane p) * (-(Δ t) (plane p))) (box a b) :=
    ContinuousOn.mul (fun p hp =>
      ((hh p hp).1.continuousAt.comp plane.continuousAt).continuousWithinAt)
        ((continuous_lap ht).comp plane.continuous).neg.continuousOn
  have H := integral_divergence_prod_Icc_of_hasFDerivAt_off_countable_of_le
    (F 1) (F I) (fderiv ℝ (F 1)) (fderiv ℝ (F I)) (a,-1) (b,1)
    ⟨hab,by norm_num⟩ ∅ countable_empty (hc _) (hc _) (hi _) (hi _)
    (Hc.integrableOn_Icc.congr (ae_restrict_of_forall_mem measurableSet_Icc hdv.symm))
  have edge (x y : ℝ) (hy : |y| = 1) : F I (x,y) = 0 := by
    have hn : plane (x,y) ∉ tsupport t := by
      intro he
      have hl : ‖plane (x,y)‖ < 1 := by simpa using hs he
      have hi : |y| ≤ ‖plane (x,y)‖ := abs_im_le_norm (plane (x,y))
      exact (not_lt_of_ge (hy ▸ hi : 1 ≤ ‖plane (x,y)‖)) hl
    simp [F,flux,d,image_eq_zero_of_notMem_tsupport hn,fderiv_of_notMem_tsupport ℝ hn]
  rw [box, ← setIntegral_congr_fun measurableSet_Icc hdv, H]
  simp only [edge _ 1 (by norm_num), edge _ (-1) (by norm_num),
    intervalIntegral.integral_zero, sub_zero, zero_add]
  rfl

end DiskDet.DiameterGreen
