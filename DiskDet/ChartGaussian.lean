import DiskDet.ChartDual
import DiskDet.HalfPlane

/-! # Gaussian covariance with the omitted scalar

The minus sign in the mixed term records that the removed value
equals minus the recentered field at the preimage of zero.
-/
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
local instance prob_std : IsProbabilityMeasure Pstd := by
  unfold Loops.coordinateLaw
  infer_instance

variable (c : Chart) {ι : Type} [Fintype ι]

def scalar (x : ℕ → ℝ) := pointValue
  ⟨c.act 0,c.interior (mem_ball_self (by norm_num))⟩ (harmonicDistribution x)

def recenter (x : ℕ → ℝ) (z : D) :=
  pointValue ⟨c.act z,c.interior z.property⟩ (harmonicDistribution x) - c.scalar x

theorem measurable_scalar : Measurable c.scalar :=
  (measurable_pointValue _).comp measurable_harmonicDistribution

theorem measurable_recenter (z : D) : Measurable (fun x => c.recenter x z) :=
  ((measurable_pointValue _).comp measurable_harmonicDistribution).sub c.measurable_scalar

theorem scalar_ae : ∀ᵐ x ∂Pstd, c.scalar x = field x (c.act 0) := by
  filter_upwards [harmonic_path_ae] with x hx
  exact congrFun hx ⟨c.act 0,c.interior (mem_ball_self (by norm_num))⟩

theorem recenter_ae : ∀ᵐ x ∂Pstd, ∀ z : D,
    c.recenter x z = pullback c.u c.a x z := by
  filter_upwards [harmonic_path_ae,c.scalar_ae] with x hx he z
  exact congrArg₂ (· - ·) (congrFun hx ⟨c.act z,c.interior z.property⟩) he

private theorem symmetry {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) : K z w = K w z :=
  (mode_covariance hz hw).unique
    ((mode_covariance hw hz).congr_fun fun _ => mul_comm _ _)

theorem finite_pair (z : ι → D) :
    GaussianPair Pstd (fun x i => c.recenter x (z i)) c.scalar
      (fun i => K (z i) c.a) (K c.a c.a) := by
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
  let w : ι ⊕ Unit → ℂ := Sum.elim p (fun _ => c.a)
  have hw : ∀ i ∈ Finset.univ, ‖w i‖ < 1 := by
    rintro (i | i) _
    · exact hz i
    · exact c.ha
  let V := ∑ i, ∑ j, b i * b j * K (w i) (w j)
  have hv : 0 ≤ V := hasSum_le (fun j => sq_nonneg _) hasSum_zero (linear_variance _ b w hw)
  refine ⟨V.toNNReal,?_,?_⟩
  · refine Eq.trans ?_ (Eq.trans (pullback_joint_linear_law c.hu c.ha (fun i => t * d i)
      p hz s) ?_)
    · apply Measure.map_congr
      filter_upwards [c.recenter_ae,c.scalar_ae] with x hx hs
      rw [he,Finset.mul_sum,hs]
      simp only [hx,p,act,mul_assoc]
    · refine Eq.trans ?_ (field_linear_gaussian _ b w hw)
      congr 1
      funext x
      simp only [Fintype.sum_sum_type, b, w, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique,
        neg_mul,sub_eq_add_neg]
  · rw [Real.coe_toNNReal _ hv,he]
    simp only [V,b,w,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,
      Finset.sum_add_distrib,Finset.mul_sum]
    have sym (i : ι) : K c.a (p i) = K (p i) c.a := symmetry c.ha (hz i)
    simp_rw [sym]
    have hp : ∑ i, ∑ j, t * d i * (t * d j) * K (p i) (p j) =
        ∑ i, ∑ j, t ^ 2 * (d i * d j * K (p i) (p j)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hp]
    have h₁ : ∑ i, t * d i * -s * K (p i) c.a = -(t*s) * ∑ i, d i * K (z i) c.a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by dsimp [p]; ring
    have h₂ : ∑ i, -s * (t * d i) * K (p i) c.a = -(t*s) * ∑ i, d i * K (z i) c.a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by dsimp [p]; ring
    rw [h₁,h₂,← Finset.mul_sum]
    ring

end Chart
end DiskDet.Sobolev

