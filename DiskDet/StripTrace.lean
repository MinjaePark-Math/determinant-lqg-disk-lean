import DiskDet.DiameterLaw
import DiskDet.SemicircleZoom
import DiskDet.SobolevPotential

/-! Transport of continuous zero-extended representatives for the
semicircle vectors by disk automorphisms. -/
open Complex MeasureTheory InnerProductSpace Metric Filter Set
open scoped Topology RealInnerProductSpace ContDiff ComplexConjugate
noncomputable section
namespace DiskDet.DiameterGreen
open Sobolev Semicircle
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

theorem detect {u : Plain} (hu : u ∈ Neumann.diskOnly ℝ) (he : observe u = 0) :
    u = 0 := by
  apply Neumann.diskOnly_zero ℝ hu
  apply (ae_restrict_iff' measurableSet_ball).mpr
  apply isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (((Lp.memLp u).locallyIntegrable (by norm_num)).locallyIntegrableOn D)
  intro f hf _ hs
  let t : Test := ⟨f,hf,hs⟩
  have hz := Sobolev.pairing u t
  rw [he,inner_zero_left,L2.inner_def] at hz
  refine Eq.trans ?_ hz.symm
  apply integral_congr_ae
  filter_upwards [values_ae t] with z h
  rw [h,RCLike.inner_apply']
  simp [t,mul_comm]

theorem representative {u : H0} {f : ℂ → ℝ} (hf : Continuous f)
    (hr : Represents (observe (toL2 u)) f) :
    (toL2 u : ℂ → ℝ) =ᵐ[volume] D.indicator f := by
  have ht : toL2 u ∈ Neumann.diskOnly ℝ := by
    rw [← Neumann.area_bulk]
    exact Neumann.area_supported _
  have he : toL2 u = HarmonicMass.plane f hf := by
    apply sub_eq_zero.mp
    apply detect ((Neumann.diskOnly ℝ).sub_mem ht (Neumann.plane_support f hf))
    rw [map_sub,sub_eq_zero]
    exact Chart.eq_by_tests fun t => (hr t).trans (read_plane t _ _).symm
  rw [he]
  exact HarmonicMass.plane_ae _ _


def pullZero (c : Chart) (f : ℂ → ℝ) := D.indicator (f ∘ c.act)

variable {f : ℂ → ℝ} {u : H0} {r : ℝ}

theorem pull_cont (c : Chart) (hf : Continuous f) (hz : ∀ z, z ∉ D → f z = 0) :
    Continuous (pullZero c f) := by
  apply continuous_indicator
  · intro z hb
    have hs := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hb)
    exact hz _ (by
      rw [mem_ball_zero_iff]
      exact not_lt.mpr (c.circle ⟨z,hs⟩).ge)
  · intro z hb
    exact (hf.continuousAt.comp
      (c.regular (mem_closedBall_zero_iff.mp
        (closure_ball_subset_closedBall hb))).continuousAt).continuousWithinAt

theorem pull_read (c : Chart) (h : Represents (observe (toL2 u)) f) :
    Represents (observe (toL2 (c.action u))) (pullZero c f) := by
  rw [← c.intertwine]
  intro t
  rw [c.represents_dual h t]
  exact setIntegral_congr_fun measurableSet_ball fun z hz => by
    rw [pullZero,indicator_of_mem hz]

theorem pull_ae (c : Chart) (hf : Continuous f) (hz : ∀ z, z ∉ D → f z = 0)
    (h : Represents (observe (toL2 u)) f) :
    (toL2 (c.action u) : ℂ → ℝ) =ᵐ[volume] pullZero c f := by
  simpa only [pullZero,indicator_indicator,inter_self] using
    representative (pull_cont c hf hz) (pull_read c h)

theorem arc_read_at (x : ℝ) (hr : 0 < r) (hf : Continuous f) (hz : ∀ z, z ∉ D → f z = 0)
    (h : Represents (observe (toL2 u)) f) :
    ⟪traceVector x hr,u⟫_ℝ = avg x r (f ∘ chart) := by
  rw [← (zoom x hr).unitary.inner_map_map,traceVector_zoom]
  change ⟪traceVector 0 one_pos,(zoom x hr).action u⟫_ℝ = _
  rw [trace_continuous_rep (pull_cont _ hf hz) (pull_ae _ hf hz h)]
  unfold avg
  rw [intervalIntegral.integral_of_le Real.pi_pos.le,intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  have ha := arch_pos 0 one_pos hθ
  rw [Function.comp_apply,pullZero,indicator_of_mem (mem_ball_zero_iff.mpr (chart_lt ha)),
    Function.comp_apply,zoom_action x hr ha]
  simp [window,loc,circleMap]

theorem arc_read (hr : 0 < r) (hf : Continuous f) (hz : ∀ z, z ∉ D → f z = 0)
    (h : Represents (observe (toL2 u)) f) :
    ⟪traceVector 0 hr,u⟫_ℝ = avg 0 r (f ∘ chart) :=
  arc_read_at 0 hr hf hz h

end DiskDet.DiameterGreen
