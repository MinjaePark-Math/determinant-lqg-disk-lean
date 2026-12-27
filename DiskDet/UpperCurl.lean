import DiskDet.UpperEnergy

/-! Transfer the weak curl equation from the upper half-plane to the disk.
The compact tests for curl are scalars, unlike the test densities for the field. -/
open Complex MeasureTheory InnerProductSpace Metric Filter Set
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace DiskDet.Upper
open Sobolev Semicircle
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 110000

open Sobolev.Neumann
open scoped ComplexConjugate InnerProductSpace

theorem scalar_support (t : Test) :
    tsupport (H.indicator (t.val ∘ chart)) ⊆ f '' tsupport t.val := by
  apply closure_minimal _ (IsCompact.image_of_continuousOn (compact t)
    (cont_f.mono (inside t))).isClosed
  intro w hw
  by_cases h : w ∈ H
  · exact ⟨chart w,subset_tsupport _ (fun e => hw (by simp [h,e])),right h⟩
  exact (hw (indicator_of_notMem h _)).elim

def liftScalar (t : Test) : TestH where
  val := H.indicator (t.val ∘ chart)
  regular := by
    have hs := scalar_support t
    apply contDiff_iff_contDiffAt.mpr
    intro w
    by_cases h : w ∈ H
    · apply ((smooth t).contDiffAt.comp w ((smooth_chart h).restrict_scalars ℝ)).congr_of_eventuallyEq
      filter_upwards [open_H.mem_nhds h] with y hy
      exact indicator_of_mem (s := H) hy (t.val ∘ chart)
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp ?_)
    intro e
    obtain ⟨z,hz,rfl⟩ := hs e
    exact h (toHalf (inside t hz))
  compact := (IsCompact.image_of_continuousOn (compact t) (cont_f.mono (inside t))).of_isClosed_subset
    (isClosed_tsupport _) (scalar_support t)
  inside := (scalar_support t).trans (image_subset_iff.mpr fun _ h => toHalf (inside t h))

def square (v : ℂ → ℂ) := Measurable v ∧ MemLp v 2 (volume.restrict H)

variable {v : ℂ → ℂ} (hv : square v)

include hv in
theorem square.mem : MemLp (D.indicator (down v)) 2 volume :=
  (memLp_indicator_iff_restrict measurableSet_ball).mpr ((down_mem_iff hv.1).mp hv.2)

def rep (hv : square v) : Grad := hv.mem.toLp _

theorem rep_ae : (rep hv : ℂ → ℂ) =ᵐ[volume] D.indicator (down v) := hv.mem.coeFn_toLp

theorem rep_inner (u : ℂ → ℝ) (hu : ContDiff ℝ ∞ u) :
    ⟪diskGrad u hu,rep hv⟫_ℂ = ∫ w in H, v w * conj (gradient (u ∘ chart) w) := by
  rw [grad_inner,down_pair]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (rep_ae hv)] with z hz he
  rw [he,indicator_of_mem hz,down_chart hu hz]

def irrotational (v : ℂ → ℂ) : Prop :=
  ∀ t : TestH, (∫ w in H, v w * conj (gradient t.val w)).im = 0

theorem rep_energy (hc : irrotational v) : rep hv ∈ energySpace := by
  rw [energy_iff_curl]
  constructor
  · change ∀ᵐ z ∂(volume : Measure ℂ), z ∉ D → rep hv z = 0
    filter_upwards [rep_ae hv] with z he hz
    rw [he,indicator_of_notMem hz]
  intro t
  rw [← diskGrad_test,rep_inner]
  refine Eq.trans (congrArg Complex.im ?_) (hc (liftScalar t))
  apply setIntegral_congr_fun open_H.measurableSet
  intro w hw
  have he : (liftScalar t).val =ᶠ[𝓝 w] t.val ∘ chart := by
    filter_upwards [open_H.mem_nhds hw] with a ha
    exact indicator_of_mem (s := H) ha (t.val ∘ chart)
  simp only [gradient,he.fderiv_eq]

theorem rep_zero (hz : rep hv = 0) : v =ᵐ[volume.restrict H] 0 := by
  have he : down v =ᵐ[volume.restrict D] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae (rep_ae hv),
      ae_restrict_of_ae (Lp.coeFn_zero ℂ 2 (volume : Measure ℂ))] with z hd h k
    rw [indicator_of_mem hd,hz,k] at h
    exact h.symm
  have hi := (memLp_two_iff_integrable_sq_norm hv.1.aestronglyMeasurable).mp hv.2
  have he' : (∫ w in H, ‖v w‖^2) = 0 := by
    rw [change_area]
    apply integral_eq_zero_of_ae
    filter_upwards [he,ae_restrict_mem measurableSet_ball] with z h hd
    have hk := down_norm v hd
    rw [h,Pi.zero_apply,norm_zero,zero_pow (by decide : 2 ≠ 0),jac_det (smooth_f hd),
      J,abs_of_nonneg (sq_nonneg _),smul_eq_mul] at hk
    exact hk.symm
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ (fun w => sq_nonneg ‖v w‖)) hi).mp he'] with w hw
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hw)

end DiskDet.Upper
