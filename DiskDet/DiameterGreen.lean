import DiskDet.DiameterOffset
import DiskDet.SemicircleJump

/-! Distributional source of the Cayley correction in Lemma B.1. -/
open Complex MeasureTheory InnerProductSpace Metric Filter Set
open scoped Topology
noncomputable section
namespace DiskDet.DiameterGreen
open CayleyKernel
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

theorem split_box {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    (∫ p in box (-1) 1, g p) =
      (∫ p in box (-1) 0, g p) + ∫ p in box 0 1, g p := by
  let L := box (-1) 0
  let R := box 0 1
  have he : box (-1) 1 = L ∪ (R \ L) := by
    ext p
    simp only [L, R, box, mem_union, mem_diff, mem_Icc]
    rcases p with ⟨x,y⟩
    simp only [Prod.mk_le_mk]
    grind
  have hn : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 0 := by
    rw [ae_iff]
    change (volume.prod volume) _ = 0
    apply measure_mono_null (t := ({0} : Set ℝ) ×ˢ (univ : Set ℝ))
    · exact fun p hp => ⟨not_not.mp hp, mem_univ _⟩
    simp [Measure.prod_prod]
  have hr : R \ L =ᵐ[volume] R := by
    filter_upwards [hn] with p hp
    apply propext
    exact ⟨fun h => h.1, fun h => ⟨h, fun k => hp (le_antisymm k.2.1 h.1.1)⟩⟩
  have hR : IntegrableOn g R := hg.continuousOn.integrableOn_Icc
  rw [he, setIntegral_union (s := L) (t := R \ L) disjoint_sdiff_right
    (measurableSet_Icc.diff measurableSet_Icc) hg.continuousOn.integrableOn_Icc
    (hR.mono_set diff_subset), setIntegral_congr_set hr]

variable {t : ℂ → ℝ}

private theorem side {a b s : ℝ} (hab : a ≤ b)
    (hn : ∀ p ∈ box a b, s + p.1 ≠ 0)
    (he : ∀ p ∈ box a b, offset (plane p) = branch s (plane p))
    (ht : ContDiff ℝ 2 t) (hs : tsupport t ⊆ ball 0 1) :
    (∫ p in box a b, offset (plane p) * (-(Δ t) (plane p))) =
      (∫ y : ℝ in -1..1, flux (branch s) t 1 (plane (b,y))) -
      ∫ y : ℝ in -1..1, flux (branch s) t 1 (plane (a,y)) := by
  rw [← rectangle hab (fun p hp => branch_harmonic (z := plane p) (hn p hp)) ht hs]
  exact setIntegral_congr_fun measurableSet_Icc (fun p hp => by rw [he p hp])

theorem box_green (ht : ContDiff ℝ 2 t) (hs : tsupport t ⊆ ball 0 1) :
    (∫ p in box (-1) 1, offset (plane p) * (-(Δ t) (plane p))) =
      ∫ y : ℝ in -1..1, 4 / (1+y^2) * t (plane (0,y)) := by
  have edge (s : ℝ) (hs' : |s| = 1) (y : ℝ) : flux (branch s) t 1 (plane (s,y)) = 0 := by
    have hn : plane (s,y) ∉ tsupport t := by
      intro he
      have hl : ‖plane (s,y)‖ < 1 := by simpa using hs he
      have hi : |s| ≤ ‖plane (s,y)‖ := abs_re_le_norm (plane (s,y))
      exact (not_lt_of_ge (hs' ▸ hi : 1 ≤ ‖plane (s,y)‖)) hl
    simp [flux,d,image_eq_zero_of_notMem_tsupport hn,fderiv_of_notMem_tsupport ℝ hn]
  have hi (s : ℝ) (hn : s ≠ 0) :
      IntervalIntegrable (fun y : ℝ => flux (branch s) t 1 (plane (0,y))) volume (-1) 1 := by
    apply Continuous.intervalIntegrable
    apply continuous_iff_continuousAt.mpr
    intro y
    have hm : HarmonicAt (branch s) (plane (0,y)) :=
      branch_harmonic (show s + 0 ≠ 0 by simpa using hn)
    exact (fd hm.1 ht.contDiffAt 1).continuousAt.comp (f := fun u : ℝ => plane (0,u))
      (show ContinuousAt (fun u : ℝ => plane (0,u)) y by fun_prop)
  rw [split_box (g := fun p => offset (plane p) * (-(Δ t) (plane p)))
      ((Semicircle.offset_continuous.comp plane.continuous).mul
        ((continuous_lap ht).comp plane.continuous).neg),
    side (s := -1) (by norm_num : (-1:ℝ) ≤ 0)
      (fun p hp => by linarith [show p.1 ≤ 0 from hp.2.1])
      (fun p hp => (branches _).1 hp.2.1) ht hs,
    side (s := 1) (by norm_num : (0:ℝ) ≤ 1)
      (fun p hp => by linarith [show 0 ≤ p.1 from hp.1.1])
      (fun p hp => (branches _).2 hp.1.1) ht hs]
  simp only [edge (-1) (by norm_num),edge 1 (by norm_num), intervalIntegral.integral_zero,
    sub_zero, zero_sub, ← sub_eq_add_neg]
  rw [← intervalIntegral.integral_sub (hi (-1) (by norm_num)) (hi 1 one_ne_zero)]
  exact intervalIntegral.integral_congr fun y _ => flux_jump t y

/-- The positive Laplacian of r is the measure 4 dy/(1+y²) on the imaginary diameter. -/
theorem disk_green (ht : ContDiff ℝ 2 t) (hs : tsupport t ⊆ ball 0 1) :
    (∫ z in ball (0 : ℂ) 1, offset z * (-(Δ t) z)) =
      ∫ y : ℝ in -1..1, 4 / (1+y^2) * t (plane (0,y)) := by
  have off (z : ℂ) (hz : z ∉ ball (0:ℂ) 1) : offset z * (-(Δ t) z) = 0 := by
    have hn : z ∉ tsupport t := fun h => hz (hs h)
    rw [(laplacian_congr_nhds (notMem_tsupport_iff_eventuallyEq.mp hn)).eq_of_nhds]
    change offset z * (-(Δ (fun _ : ℂ => (0:ℝ))) z) = 0
    simp [laplacian_eq_iteratedFDeriv_complexPlane]
  rw [← box_green ht hs, setIntegral_eq_integral_of_forall_compl_eq_zero off,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact ((volume_preserving_equiv_real_prod.symm measurableEquivRealProd).integral_comp
      measurableEquivRealProd.symm.measurableEmbedding (fun z => offset z * (-(Δ t) z))).symm
  intro p hp
  apply off
  intro hz
  have hn : ‖plane p‖ < 1 := by simpa using hz
  have hx : |p.1| ≤ 1 := (abs_re_le_norm (plane p)).trans hn.le
  have hy : |p.2| ≤ 1 := (abs_im_le_norm (plane p)).trans hn.le
  exact hp ⟨⟨(abs_le.mp hx).1,(abs_le.mp hy).1⟩,⟨(abs_le.mp hx).2,(abs_le.mp hy).2⟩⟩

theorem plane_zero (y : ℝ) : plane (0,y) = I * y := by
  rw [plane, equivRealProdCLM_symm_apply]
  simp [mul_comm]

open Semicircle Sobolev
theorem cayley_coefficient (t : Test) :
    coefficient t cayleyDrift = coefficient t (unitCorrection + unitShift • oneImage) := by
  rw [cayleyDrift, coefficient_eval, jump_pairing,
    disk_green ((smooth t).of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))) (inside t)]
  simp_rw [jump_eq, plane_zero, mul_comm (t.val _)]

end DiskDet.DiameterGreen
