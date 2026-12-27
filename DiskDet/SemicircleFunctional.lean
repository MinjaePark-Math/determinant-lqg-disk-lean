import DiskDet.SemicircleDirichlet
import DiskDet.FreeField

/-! # The semicircle functional on the Dirichlet completion

Extend the literal angular integral from the dense subspace of smooth
compactly supported tests. Pairing its Riesz vector with the Gaussian
coefficients gives the semicircle average of the zero-boundary component.
-/
open MeasureTheory Real Filter Topology Set
open scoped InnerProductSpace
noncomputable section
namespace DiskDet.Semicircle
open Sobolev
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

variable (x : ℝ) {r : ℝ} (hr : 0 < r)
include hr

theorem trace_good (f : Test) : Good x r (f.val ∘ chart) := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le pi_pos.le]
  intro θ hθ
  exact (((smooth f).continuous.continuousAt.comp (chart_cont (arch_im x hr hθ))).comp
    (f := circleMap x r) (continuous_circleMap x r).continuousAt).continuousWithinAt

def traceLinear (hr : 0 < r) : Test →ₗ[ℝ] ℝ where
  toFun := traceValue x r
  map_add' f g := avg_add (trace_good x hr f) (trace_good x hr g)
  map_smul' a f := avg_mul x r a (f.val ∘ chart)

def traceConst := √2 * (2 * π + 1)

theorem trace_bound (f : Test) :
    ‖traceValue x r f‖ ≤ traceConst * ‖into f‖ := by
  unfold traceConst
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_eq_abs,sq_abs,mul_pow,mul_pow,sq_sqrt (by norm_num)]
  exact trace_bound_sq f x hr

def testEquiv : Test ≃ₗ[ℝ] G₀ :=
  LinearEquiv.ofBijective normalized.rangeRestrict
    ⟨fun _ _ he => into_injective (congrArg inc he),by rintro ⟨_,f,rfl⟩;exact ⟨f,rfl⟩⟩

omit hr in
theorem testEquiv_into (p : G₀) : into (testEquiv.symm p) = inc p :=
  congrArg inc (testEquiv.apply_symm_apply p)

def traceOnRange (hr : 0 < r) : G₀ →L[ℝ] ℝ :=
  ((traceLinear x hr).comp testEquiv.symm.toLinearMap).mkContinuous traceConst (by
    intro p
    have h := trace_bound x hr (testEquiv.symm p)
    rw [testEquiv_into] at h
    exact h)

def traceMap (hr : 0 < r) : H0 →L[ℝ] ℝ :=
  (traceOnRange x hr).extend inc dense_inc iso_inc.isUniformInducing

theorem trace_apply (f : Test) :
    traceMap x hr (into f) = traceValue x r f := by
  change traceMap x hr (inc (testEquiv f)) = _
  rw [traceMap,ContinuousLinearMap.extend_eq]
  change traceValue x r (testEquiv.symm (testEquiv f)) = _
  rw [testEquiv.symm_apply_apply]

theorem trace_norm : ‖traceMap x hr‖ ≤ traceConst := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by unfold traceConst; positivity)
  intro u
  have hc : IsClosed {v : H0 | ‖traceMap x hr v‖ ≤ traceConst * ‖v‖} :=
    isClosed_le (traceMap x hr).continuous.norm (continuous_const.mul continuous_norm)
  refine closure_minimal ?_ hc (dense_into u)
  rintro _ ⟨f,rfl⟩
  change ‖traceMap x hr (into f)‖ ≤ _
  rw [trace_apply]
  exact trace_bound x hr f

def traceVector (hr : 0 < r) := (InnerProductSpace.toDual ℝ H0).symm (traceMap x hr)

theorem trace_inner (u : H0) :
    ⟪traceVector x hr,u⟫_ℝ = traceMap x hr u :=
  InnerProductSpace.toDual_symm_apply

theorem vector_bound : ‖traceVector x hr‖ ≤ traceConst := by
  rw [traceVector,LinearIsometryEquiv.norm_map]
  exact trace_norm x hr

variable (B : SmoothBasis)

theorem coeff_sum (y : ℝ) {s : ℝ} (hs : 0 < s) :
    HasSum (fun j => traceValue x r (B.e j) * traceValue y s (B.e j))
      ⟪traceVector x hr,traceVector y hs⟫_ℝ := by
  let b := HilbertBasis.mk B.ortho B.total.ge
  convert b.hasSum_inner_mul_inner (traceVector x hr) (traceVector y hs) using 1
  funext j
  rw [real_inner_comm (traceVector y hs) (b j),trace_inner,trace_inner]
  simp only [b,HilbertBasis.coe_mk,Function.comp_apply,trace_apply]

theorem coeff_square :
    HasSum (fun j => traceValue x r (B.e j)^2) (‖traceVector x hr‖^2) := by
  simpa only [sq,real_inner_self_eq_norm_sq] using coeff_sum x hr B x hr

theorem coeff_summable : Summable (fun j => ‖traceValue x r (B.e j)‖ ^ 2) := by
  simpa only [norm_eq_abs,sq_abs] using (coeff_square x hr B).summable

end DiskDet.Semicircle
end
