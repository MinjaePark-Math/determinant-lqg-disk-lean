import DiskDet.BarrierSupport

/-! # Cameron–Martin formula at an arbitrary interior insertion -/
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

def valAt (x : ℕ → ℝ) (v : D) := field (clean x) v

theorem measurable_valAt (v : D) : Measurable (fun x => valAt x v) := by
  let F (n : ℕ) (x : ℕ → ℝ) := ∑ j ∈ Finset.range n, clean x j * mode j v
  have hm (n) : Measurable (F n) := by
    apply Finset.measurable_sum
    exact fun j _ => ((measurable_pi_apply _).comp measurable_clean).mul measurable_const
  apply measurable_of_tendsto_metrizable' atTop hm
  exact tendsto_pi_nhds.mpr fun x =>
    ((field_locally (clean_weight x)).hasSum v.property).tendsto_sum_nat

theorem kernel_sym (u v : D) : K u v = K v u := by
  rw [← Neumann.kernel_pairing,← Neumann.kernel_pairing,real_inner_comm]

theorem val_pair (z : ι → D) (v : D) :
    GaussianPair Pstd (fun x i => valAt x (z i)) (fun x => -valAt x v)
      (fun i => K (z i) v) (K v v) := by
  classical
  intro L
  let e := fun i : ι => fun k : ι => if i = k then (1 : ℝ) else 0
  let d := fun i => L (e i)
  have he (v : ι → ℝ) : L v = ∑ i, d i * v i := by
    have hv : ∑ i, v i • e i = v := by
      funext k
      simp [Finset.sum_apply, e, mul_ite]
    have hs := congrArg L hv
    rw [map_sum] at hs
    simpa only [d,map_smul,smul_eq_mul,mul_comm] using hs.symm
  let p := fun i => (z i).val
  have hz (i : ι) : ‖p i‖ < 1 := mem_ball_zero_iff.mp (z i).property
  refine ⟨∑ i, ∑ j, d i * d j * K (p i) (p j),fun t s => ?_⟩
  let b : ι ⊕ Unit → ℝ := Sum.elim (fun i => t * d i) (fun _ => -s)
  let w : ι ⊕ Unit → ℂ := Sum.elim p (fun _ => v.val)
  have hw : ∀ i ∈ Finset.univ, ‖w i‖ < 1 := by
    rintro (i | i) _
    · exact hz i
    · exact (mem_ball_zero_iff.mp v.property)
  let V := ∑ i, ∑ j, b i * b j * K (w i) (w j)
  have hv : 0 ≤ V := hasSum_le (fun j => sq_nonneg _) hasSum_zero (linear_variance _ b w hw)
  refine ⟨V.toNNReal,?_,?_⟩
  · refine Eq.trans ?_ (field_linear_gaussian _ b w hw)
    apply Measure.map_congr
    filter_upwards [clean_ae] with x hx
    rw [he,Finset.mul_sum]
    simp only [valAt,hx,Fintype.sum_sum_type,b,w,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,
      neg_mul,mul_neg,p,mul_assoc]
  · rw [Real.coe_toNNReal _ hv,he]
    simp only [V,b,w,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,
      Finset.sum_add_distrib,Finset.mul_sum]
    have sym (i : ι) : K v.val (p i) = K (p i) v.val := kernel_sym v (z i)
    simp_rw [sym]
    have hp : ∑ i, ∑ j, t * d i * (t * d j) * K (p i) (p j) =
        ∑ i, ∑ j, t ^ 2 * (d i * d j * K (p i) (p j)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hp]
    have h₁ : ∑ i, t * d i * -s * K (p i) v.val = -(t*s) * ∑ i, d i * K (z i) v.val := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by dsimp [p]; ring
    have h₂ : ∑ i, -s * (t * d i) * K (p i) v.val = -(t*s) * ∑ i, d i * K (z i) v.val := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by dsimp [p]; ring
    rw [h₁,h₂,← Finset.mul_sum]
    ring


def insertion (v : D) (t : ℝ) (x : ℕ → ℝ) := tilt (-t) (K v v) (-valAt x v)

theorem insertion_meas (v : D) (t : ℝ) : Measurable (insertion v t) := by
  have hm := measurable_valAt v
  unfold insertion tilt
  fun_prop

theorem val_shift (z : ι → D) (v : D) (t : ℝ) :
    ((Pstd).withDensity (insertion v t)).map (fun x i => valAt x (z i) - t * K (z i) v) =
      (Pstd).map (fun x i => valAt x (z i)) := by
  have hm : Measurable (fun x i => valAt x (z i)) :=
    measurable_pi_lambda _ fun i => measurable_valAt _
  have h := cancel_shift (val_pair z v) hm (measurable_valAt v).neg (-t)
  have he (x) : (fun i => valAt x (z i)) + (-t) • (fun i => K (z i) v) =
      (fun i => valAt x (z i) - t * K (z i) v) := by
    funext i
    simp [sub_eq_add_neg]
  simp_rw [he] at h
  exact h

end Barrier

end Chart
end DiskDet.Sobolev

