import DiskDet.DiskFlux
import DiskDet.SobolevPotential
import DiskDet.DiskAnomaly

/-! # The continuous representative has zero circle average

The trace functional is first defined on value/gradient pairs.
Its smooth evaluation uses the radial integral identity. Thus the
abstract extension on the Gaussian basis has the literal normalization
on every smooth datum, including those with nonconstant boundary trace.
-/
open MeasureTheory Complex Set Metric InnerProductSpace
open scoped RealInnerProductSpace ComplexConjugate ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 750000
noncomputable section
namespace DiskDet.Sobolev.Neumann
open HarmonicMass

open scoped Real

def unitValue : Plain := plane (fun _ => 1) continuous_const

private theorem id_mem : MemLp (D.indicator (id : ℂ → ℂ)) 2 volume :=
  (memLp_indicator_iff_restrict measurableSet_ball).mpr (disk_mem continuous_id)

def position : Grad := id_mem.toLp _

theorem unit_inner (f : Plain) : ⟪unitValue,f⟫_ℝ = ∫ z in D, f z := by
  rw [L2.inner_def, ← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [plane_ae (fun _ => 1) continuous_const] with z h
  change unitValue z = _ at h
  rw [h,RCLike.inner_apply']
  by_cases hz : z ∈ D <;> simp [hz]

theorem position_inner (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) :
    ⟪position,diskGrad f hf⟫_ℝ = ∫ z in D, fderiv ℝ f z z := by
  rw [real_inner_comm, L2.inner_def, ← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [id_mem.coeFn_toLp,diskGrad_ae hf] with z h k
  change position z = _ at h
  rw [h,k]
  by_cases hz : z ∈ D
  · simp only [indicator_of_mem hz,id_eq]
    exact InnerProductSpace.toDual_symm_apply
  · simp [hz]

/-- Unnormalized circle integral. The two components are continuous
linear functionals of the values and the weak derivatives in L². -/
def traceIntegral (f : Plain) (g : Grad) := 2 * ⟪unitValue,f⟫_ℝ + ⟪position,g⟫_ℝ

def traceMean (f : Plain) (g : Grad) := (2 * π)⁻¹ * traceIntegral f g

theorem trace_smooth (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) :
    traceIntegral (plane f hf.continuous) (diskGrad f hf) = 2 * π * boundaryMean f := by
  have h₁ : IntegrableOn f D := (hf.continuous.continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : ℂ) 1)).mono_set ball_subset_closedBall
  have h₂ : IntegrableOn (fun z => fderiv ℝ f z z) D :=
    (((hf.continuous_fderiv (by simp)).clm_apply continuous_id).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℂ) 1)).mono_set ball_subset_closedBall
  unfold traceIntegral unitValue boundaryMean
  rw [position_inner,plane_inner,← integral_flux hf]
  unfold flux
  rw [integral_add (h₁.const_mul 2) h₂]
  simp only [one_mul, integral_const_mul]

theorem traceMean_smooth (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) :
    traceMean (plane f hf.continuous) (diskGrad f hf) = Real.circleAverage f 0 1 := by
  rw [traceMean,trace_smooth,inv_mul_cancel_left₀ (by positivity)]
  rfl

theorem trace_area (x : Energy) : traceIntegral (area x) (derivMap x) = 0 := by
  let T : Energy →L[ℝ] ℝ := (2 : ℝ) • (innerSL ℝ unitValue).comp area +
    (innerSL ℝ position).comp derivMap
  have ht (y : Energy) : T y = traceIntegral (area y) (derivMap y) := rfl
  have he : T = 0 := by
    apply total_maps
    · intro t
      rw [ht,area_test,← ofSmooth_test,deriv_smooth,trace_smooth,boundary_test,mul_zero]
      rfl
    · intro j
      rw [ht,area_mode,← ofSmooth_mode,deriv_smooth]
      change traceIntegral (plane (mode j) _) (diskGrad (mode j) _) = 0
      rw [trace_smooth (mode j) (HarmonicMoments.harmonic_smooth j),boundaryMean,
        HarmonicEnergy.circle_average,mul_zero]
  rw [← ht,he]
  rfl

theorem traceMean_area (x : Energy) : traceMean (area x) (derivMap x) = 0 := by
  rw [traceMean,trace_area,mul_zero]

theorem const_gradient (c : ℝ) :
    diskGrad (fun _ => c) contDiff_const = 0 := by
  apply Lp.ext
  filter_upwards [diskGrad_ae (f := fun _ => c) contDiff_const,Lp.coeFn_zero ℂ 2
    (volume : Measure ℂ)] with z h k
  rw [h,k]
  by_cases hz : z ∈ D <;> simp [hz]

def constValue (c : ℝ) : Plain := plane (fun _ => c) continuous_const

theorem weak_const (c : ℝ) : WeakGrad (constValue c) 0 := by
  rw [← const_gradient c]
  exact weak_smooth _ _

theorem trace_const (c : ℝ) : traceIntegral (constValue c) 0 = 2 * π * c := by
  rw [← const_gradient c, constValue, trace_smooth _ contDiff_const,boundaryMean,
    Real.circleAverage_const]

theorem trace_sub (f u : Plain) (g v : Grad) :
    traceIntegral (f-u) (g-v) = traceIntegral f g - traceIntegral u v := by
  simp only [traceIntegral,inner_sub_right]
  ring

theorem trace_eq_unique {f u : Plain} {g : Grad} (hf : f ∈ diskOnly ℝ)
    (hu : u ∈ diskOnly ℝ) (h : WeakGrad f g) (k : WeakGrad u g)
    (ht : traceIntegral f g = traceIntegral u g) : f = u := by
  have hs := h.sub k
  rw [sub_self] at hs
  apply sub_eq_zero.mp
  apply zero_mean_const ((diskOnly ℝ).sub_mem hf hu) hs
  have he := trace_sub f u g g
  rw [sub_self,ht,sub_self,traceIntegral,inner_zero_right,add_zero,unit_inner] at he
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

/-- Recovering any W¹,² value from its energy vector subtracts
precisely its boundary mean. -/
theorem area_eq_pinned (x : Energy) {f : Plain} (hf : f ∈ diskOnly ℝ)
    (h : WeakGrad f (derivMap x)) :
    area x = f - constValue (traceMean f (derivMap x)) := by
  let c := traceMean f (derivMap x)
  have hc : constValue c ∈ diskOnly ℝ := plane_support _ _
  have hw := h.sub (weak_const c)
  rw [sub_zero] at hw
  refine trace_eq_unique (area_supported x) ((diskOnly ℝ).sub_mem hf hc) (weak_area x) hw ?_
  have he := trace_sub f (constValue c) (derivMap x) 0
  rw [sub_zero, trace_const] at he
  rw [trace_area, he]
  unfold c traceMean
  rw [mul_inv_cancel_left₀ (by positivity),sub_self]

theorem area_smooth (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) :
    area (ofSmooth f hf) = plane f hf.continuous - constValue (Real.circleAverage f 0 1) := by
  have h : WeakGrad (plane f hf.continuous) (derivMap (ofSmooth f hf)) := by
    rw [deriv_smooth]
    exact weak_smooth _ _
  rw [area_eq_pinned _ (plane_support _ _) h, deriv_smooth,traceMean_smooth]

/-- Exact agreement of the basis-independent H⁻¹ observation with
subtraction of the ordinary circle average on smooth functions. -/
theorem observation_smooth (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) :
    observation (ofSmooth f hf) = observe (plane f hf.continuous -
      constValue (Real.circleAverage f 0 1)) := by
  rw [← observe_area,ContinuousLinearMap.comp_apply,area_smooth]

end DiskDet.Sobolev.Neumann
