import DiskDet.SeriesShift

/-! # Law of countably many observations under two insertions -/
open MeasureTheory Complex Set Metric Filter InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicKernel

namespace Chart
open HarmonicMass HalfPlane
local notation "Pstd" => Loops.coordinateLaw 1
attribute [local instance] prob_std

variable (c : Chart) {ι : Type} [Fintype ι]

open UniformEmbedding ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Barrier

variable {I : Type}

def readAt (z : I → D) (x : ℕ → ℝ) (i : I) := valAt x (z i)
def drift (z : I → D) (v : D) (t : ℝ) (i : I) := t * K (z i) v

theorem read_meas (z : I → D) : Measurable (readAt z) :=
  measurable_pi_lambda _ fun _ => measurable_valAt _

theorem series_shift (z : I → D) (v : D) (t : ℝ) :
    ((Pstd).withDensity (insertion v t)).map (fun x => readAt z x - drift z v t) =
      (Pstd).map (readAt z) := by
  have hf : Measurable (fun x => readAt z x - drift z v t) :=
    measurable_pi_lambda _ fun i => (measurable_valAt (z i)).sub measurable_const
  let M : ∀ J : Finset I, Measure (J → ℝ) :=
    fun J => ((Pstd).map (readAt z)).map (J.restrict (π := fun _ => ℝ))
  letI (J : Finset I) : IsFiniteMeasure (M J) := by unfold M; infer_instance
  apply IsProjectiveLimit.unique (P := M) _ (fun _ => rfl)
  intro J
  have hm : Measurable (J.restrict (π := fun _ => ℝ)) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply i.val
  unfold M
  rw [Measure.map_map hm hf,Measure.map_map hm (read_meas z)]
  exact val_shift (fun i : J => z i) v t

theorem one_insert (z : I → D) (v : D) (t : ℝ) {F : (I → ℝ) → ℝ≥0∞}
    (hf : Measurable F) :
    (∫⁻ x, insertion v t x * F (readAt z x) ∂Pstd) =
    ∫⁻ x, F (readAt z x + drift z v t) ∂Pstd := by
  have hd : Measurable (fun f : I → ℝ => f + drift z v t) :=
    measurable_pi_lambda _ fun i => (measurable_pi_apply i).add measurable_const
  have hm : Measurable (fun x => readAt z x - drift z v t) :=
    measurable_pi_lambda _ fun i => (measurable_valAt (z i)).sub measurable_const
  have he := congrArg (fun μ : Measure (I → ℝ) => ∫⁻ u, (F ∘ (fun f => f + drift z v t)) u ∂μ)
    (series_shift z v t)
  dsimp only at he
  rw [lintegral_map (hf.comp hd) hm,lintegral_map (hf.comp hd) (read_meas z)] at he
  simp only [Function.comp_apply,sub_add_cancel] at he
  rw [lintegral_withDensity_eq_lintegral_mul _ (insertion_meas _ _) (show Measurable (fun x => F (readAt z x)) from hf.comp (read_meas z))] at he
  exact he

theorem two_insert (z : I → D) (v w : D) (t : ℝ) {F : (I → ℝ) → ℝ≥0∞}
    (hf : Measurable F) :
    (∫⁻ x, insertion v t x * (insertion w t x * F (readAt z x)) ∂Pstd) =
      ENNReal.ofReal (Real.exp (t^2 * K v w)) *
        ∫⁻ x, F (readAt z x + drift z w t + drift z v t) ∂Pstd := by
  let p : Option I → D := fun i => Option.elim i w z
  let f := fun u : Option I → ℝ =>
    tilt (-t) (K w w) (-(u none)) * F (fun i => u (some i))
  have hF : Measurable f := by
    have h : Measurable (fun u : Option I → ℝ => fun i => u (some i)) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply _
    exact Measurable.mul (by unfold tilt; fun_prop) (hf.comp h)
  have he := one_insert p v t hF
  change (∫⁻ x, insertion v t x * (insertion w t x * F (readAt z x)) ∂Pstd) =
    ∫⁻ x, tilt (-t) (K w w) (-(valAt x w + t*K w v)) * F (readAt z x + drift z v t) ∂Pstd at he
  have ha (x) : tilt (-t) (K w w) (-(valAt x w + t*K w v)) =
      ENNReal.ofReal (Real.exp (t^2 * K v w)) * insertion w t x := by
    unfold insertion tilt
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,kernel_sym w v]
    congr 2
    ring
  rw [he]
  simp_rw [ha,mul_assoc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hd : Measurable (fun u : I → ℝ => u + drift z v t) :=
    measurable_pi_lambda _ fun i => (measurable_pi_apply i).add measurable_const
  exact congrArg (fun a : ℝ≥0∞ => ENNReal.ofReal (Real.exp (t^2 * K v w)) * a)
    (one_insert z w t (hf.comp hd))

end Barrier

end Chart
end DiskDet.Sobolev

