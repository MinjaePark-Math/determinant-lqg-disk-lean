import DiskDet.DiskAutomorphism

/-! # Pullback on C∞ compactly supported disk tests -/
open MeasureTheory Complex Set Metric Filter InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicKernel

namespace Chart
variable (c : Chart) (f : Test) {z : ℂ}

def raw := D.indicator (f.val ∘ c.act)

theorem support : tsupport (c.raw f) ⊆ c.inv.act '' tsupport f.val := by
  have hc : ContinuousOn c.inv.act (tsupport f.val) := fun z hz =>
    (c.inv.regular (mem_ball_zero_iff.mp (inside f hz)).le).continuousAt.continuousWithinAt
  apply closure_minimal _ ((compact f).isCompact.image_of_continuousOn hc).isClosed
  intro z hz
  change D.indicator (f.val ∘ c.act) z ≠ 0 at hz
  have hi : z ∈ D := by
    by_contra h
    exact hz (indicator_of_notMem h _)
  rw [indicator_of_mem hi,Function.comp_apply] at hz
  exact ⟨_,subset_tsupport _ hz,c.left hi⟩

theorem raw_inside : tsupport (c.raw f) ⊆ D := by
  refine (c.support f).trans ?_
  rintro _ ⟨w,hw,rfl⟩
  exact c.inv.interior (inside f hw)

theorem local_eq (hz : z ∈ D) : c.raw f =ᶠ[𝓝 z] f.val ∘ c.act :=
  (isOpen_ball.eventually_mem hz).mono fun _ h => indicator_of_mem h _

theorem raw_smooth : ContDiff ℝ ∞ (c.raw f) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ D
  · exact (((smooth f).contDiffAt).comp z (c.regular (mem_ball_zero_iff.mp hz).le)).congr_of_eventuallyEq
      (c.local_eq f hz)
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    exact ((isClosed_tsupport _).isOpen_compl.eventually_mem
      (show z ∉ tsupport (c.raw f) from fun h => hz (c.raw_inside f h))).mono
        fun _ h => image_eq_zero_of_notMem_tsupport h

def pull : Test →ₗ[ℝ] Test where
  toFun f := ⟨c.raw f,c.raw_smooth f,c.raw_inside f⟩
  map_add' f g := by
    apply Subtype.ext
    funext z
    change c.raw (f+g) z = c.raw f z + c.raw g z
    by_cases h : z ∈ D <;> simp [raw,h]
  map_smul' r f := by
    apply Subtype.ext
    funext z
    change c.raw (r • f) z = r • c.raw f z
    by_cases h : z ∈ D <;> simp [raw,h]

theorem pull_eq (hz : z ∈ D) : (c.pull f).val z = f.val (c.act z) :=
  (c.local_eq f hz).eq_of_nhds

theorem cancel : c.pull (c.inv.pull f) = f := by
  apply Subtype.ext
  funext z
  by_cases hz : z ∈ D
  · rw [pull_eq _ _ hz,pull_eq _ _ (c.interior hz),c.left hz]
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (inside _ h)),
      image_eq_zero_of_notMem_tsupport (fun h => hz (inside _ h))]

theorem differential (hz : z ∈ D) (v : ℂ) :
    fderiv ℝ (c.pull f).val z v = fderiv ℝ f.val (c.act z) (v * deriv c.act z) := by
  change fderiv ℝ (c.raw f) z v = _
  rw [(c.local_eq f hz).fderiv_eq,
      fderiv_comp z ((smooth f).differentiable (by simp) _)
        ((c.regular (mem_ball_zero_iff.mp hz).le).differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply,c.derivative hz]

theorem dot (L M : ℂ →L[ℝ] ℝ) (w : ℂ) :
    L (1 * w) * M (1 * w) + L (I * w) * M (I * w) =
      ‖w‖ ^ 2 * (L 1 * M 1 + L I * M I) := by
  have h (T : ℂ →L[ℝ] ℝ) (v : ℂ) : T v = v.re * T 1 + v.im * T I := by
    rw [← smul_eq_mul, ← smul_eq_mul v.im, ← map_smul, ← map_smul, ← map_add]
    simp [Complex.real_smul]
  rw [one_mul,h L w,h M w,h L (I*w),h M (I*w)]
  simp only [Complex.sq_norm,normSq_apply,Complex.mul_re,Complex.mul_im,I_re,I_im]
  ring

theorem isometric (g : Test) :
    ⟪into (c.pull f), into (c.pull g)⟫_ℝ = ⟪into f,into g⟫_ℝ := by
  rw [energy,energy]
  congr 1
  refine Eq.trans ?_ (c.area_change _).symm
  apply setIntegral_congr_fun measurableSet_ball
  intro z hz
  simp only [c.differential _ hz]
  exact dot _ _ _

end Chart
end DiskDet.Sobolev

