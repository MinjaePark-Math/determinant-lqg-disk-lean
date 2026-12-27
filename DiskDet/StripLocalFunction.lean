import DiskDet.ChartDualTransport

/-! Continuous functions on the open disk define local Sobolev fields.
The construction is continuous for uniform convergence on compact sets. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Strip
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

open Sobolev Metric InnerProductSpace
open scoped RealInnerProductSpace
namespace FunctionField

abbrev K (n : ℕ) := closedBall (0 : ℂ) (localRadius n)

instance compactK (n : ℕ) : CompactSpace (K n) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

theorem subset (n : ℕ) : K n ⊆ D := closedBall_subset_ball (localRadius_lt_one n)

def includeDisk (n : ℕ) : C(↥(K n),↥D) :=
  ⟨fun z => ⟨z.1,subset n z.2⟩,continuous_subtype_val.subtype_mk _⟩

open scoped Classical in
def extend {n : ℕ} (f : C(↥(K n),ℝ)) (z : ℂ) := if h : z ∈ K n then f ⟨z,h⟩ else 0

theorem extend_meas {n : ℕ} (f : C(↥(K n),ℝ)) : Measurable (extend f) := by
  classical
  exact f.continuous.measurable.dite (measurable_const (a := (0:ℝ))) measurableSet_closedBall

theorem one_mem (n : ℕ) : MemLp ((K n).indicator (fun _ => (1:ℝ))) 2 volume :=
  memLp_indicator_const _ measurableSet_closedBall _ (.inr (isCompact_closedBall _ _).measure_lt_top.ne)

theorem extend_mem {n : ℕ} (f : C(↥(K n),ℝ)) : MemLp (extend f) 2 volume := by
  refine ((one_mem n).const_mul ‖f‖).mono' (extend_meas f).aestronglyMeasurable ?_
  apply ae_of_all
  intro z
  by_cases hz : z ∈ K n
  · rw [extend,dif_pos hz,indicator_of_mem hz,mul_one]
    exact f.norm_coe_le_norm _
  simp [extend,hz]

def image {n : ℕ} (f : C(↥(K n),ℝ)) : Plain := (extend_mem f).toLp _

theorem image_cont (n : ℕ) : Continuous (image (n := n)) := by
  let g := (one_mem n).toLp _
  have hb (u v : C(↥(K n),ℝ)) : dist (image u) (image v) ≤ ‖g‖ * dist u v := by
    rw [dist_eq_norm,dist_eq_norm,mul_comm]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (image u) (image v),(extend_mem u).coeFn_toLp,
      (extend_mem v).coeFn_toLp,(one_mem n).coeFn_toLp] with z hs hu hv hg
    change (image u) z = extend u z at hu
    change (image v) z = extend v z at hv
    change g z = _ at hg
    rw [hs,Pi.sub_apply,hu,hv,hg]
    by_cases hz : z ∈ K n
    · rw [extend,extend,dif_pos hz,dif_pos hz,indicator_of_mem hz,norm_one,mul_one]
      exact (u-v).norm_coe_le_norm _
    simp [extend,hz]
  exact (LipschitzWith.of_dist_le_mul (K := ‖g‖₊) hb).continuous

def part (f : C(↥D,ℝ)) (n : ℕ) := observe (image (f.comp (includeDisk n)))

theorem part_cont (n : ℕ) : Continuous (fun f => part f n) :=
  observe.continuous.comp ((image_cont n).comp (ContinuousMap.continuous_precomp _))

open scoped Classical in
def zeroExtend (f : C(↥D,ℝ)) (z : ℂ) := if h : z ∈ D then f ⟨z,h⟩ else 0

theorem part_pair (f : C(↥D,ℝ)) {n : ℕ} (t : Test)
    (ht : tsupport t.val ⊆ ball (0:ℂ) (localRadius n)) :
    ⟪into t,part f n⟫_ℝ = ∫ z, zeroExtend f z * t.val z := by
  rw [real_inner_comm,part,pairing,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(extend_mem (f.comp (includeDisk n))).coeFn_toLp,values_ae t] with z hz hv
  change image (f.comp (includeDisk n)) z = _ at hz
  rw [hz,hv,RCLike.inner_apply']
  by_cases hk : z ∈ K n
  · rw [zeroExtend,dif_pos (subset n hk),extend,dif_pos hk]
    simp [includeDisk,mul_comm]
  have hzero : t.val z = 0 := by
    by_contra h
    exact hk (ball_subset_closedBall (ht (subset_closure (show z ∈ Function.support t.val from h))))
  simp [hzero]

end FunctionField
end DiskDet.TripleAction.Strip
