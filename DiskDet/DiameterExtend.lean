import DiskDet.DiameterWeakLimit

/-! From compact tests to all smooth multiples of 1 - |z|².
A difference of positive defining functions avoids any assumptions
on the sign or the size of the multiplier outside the disk. -/
open Complex MeasureTheory InnerProductSpace Metric Filter Set
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace DiskDet.DiameterGreen
open Sobolev
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000


open Semicircle

def potential := D.indicator pinD

theorem potential_cont : Continuous potential := by
  apply continuous_indicator _ (pinD_closed.mono closure_ball_subset_closedBall)
  intro z hz
  exact pinD_boundary (mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hz))

theorem potential_off (z : ℂ) (hz : z ∉ D) : potential z = 0 :=
  indicator_of_notMem hz _

theorem potential_on {z : ℂ} (hz : z ∈ D) : potential z = pinD z :=
  indicator_of_mem hz _

def U := toL2 (traceVector 0 one_pos)
def residual (z : ℂ) : ℝ := potential z - U z

theorem U_integrable : IntegrableOn (fun z => U z) D := by
  letI : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  exact ((Lp.memLp U).restrict D).integrable (by norm_num)

theorem residual_integrable : IntegrableOn residual D :=
  (disk_integrable potential_cont).sub U_integrable

theorem test_mul {R : Type} [NormedCommRing R] {u v : ℂ → R}
    (hu : IntegrableOn u D) (hv : Continuous v) :
    IntegrableOn (fun z => u z * v z) D := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hv.continuousOn
  simp_rw [mul_comm (u _)]
  exact Integrable.bdd_mul' hu hv.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_ball fun z hz => hC z (ball_subset_closedBall hz))

theorem positive_test {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hD : ∀ z, 0 < g z ↔ z ∈ D) :
    (∫ z in D, residual z * Δ g z) = 0 := by
  have h := continuous_limit hg hD potential_cont potential_off
  have he : (∫ z in D, potential z * (-(Δ g) z)) =
      ∫ z in D, U z * (-(Δ g) z) := by
    refine tendsto_nhds_unique h ((weak_limit hg hD (traceVector 0 one_pos)).congr'
      (Eventually.of_forall fun n => ?_))
    rw [← bulk_weak]
    exact setIntegral_congr_fun measurableSet_ball (fun z hz => by rw [potential_on hz])
  simp only [mul_neg,integral_neg,neg_inj] at he
  simp only [residual,sub_mul]
  rw [integral_sub (test_mul (disk_integrable potential_cont) (lap_cont hg))
    (test_mul U_integrable (lap_cont hg)),he,sub_self]

def gap (z : ℂ) := 1 - ‖z‖ ^ 2

theorem gap_smooth : ContDiff ℝ ∞ gap :=
  contDiff_const.sub (ContDiff.norm_sq ℝ contDiff_id)

def lift (p : ℂ → ℝ) (z : ℂ) := gap z * (1+(p z)^2)

theorem lift_smooth {p : ℂ → ℝ} (hp : ContDiff ℝ ∞ p) : ContDiff ℝ ∞ (lift p) :=
  gap_smooth.mul (contDiff_const.add (hp.pow 2))

theorem lift_region (p : ℂ → ℝ) (z : ℂ) : 0 < lift p z ↔ z ∈ D := by
  rw [lift,mul_pos_iff_of_pos_right (by positivity),gap,D,mem_ball_zero_iff]
  constructor <;> intro h <;> nlinarith [norm_nonneg z]

theorem twice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ 2 f :=
  hf.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))

theorem gap_test {p : ℂ → ℝ} (hp : ContDiff ℝ ∞ p) :
    (∫ z in D, residual z * Δ (fun w => gap w * p w) z) = 0 := by
  let f := fun w => gap w * p w
  let a := fun w => p w + 1
  let b := fun w => p w - 1
  have hF : ContDiff ℝ ∞ f := gap_smooth.mul hp
  have ha : ContDiff ℝ ∞ (lift a) := lift_smooth (hp.add contDiff_const)
  have hb : ContDiff ℝ ∞ (lift b) := lift_smooth (hp.sub contDiff_const)
  have H : lift a = (4:ℝ) • f + lift b := by
    funext z
    simp only [lift,a,b,f,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have H' (z : ℂ) : residual z * Δ (lift a) z =
      4 * (residual z * Δ f z) + residual z * Δ (lift b) z := by
    have hc : ContDiffAt ℝ 2 ((4:ℝ) • f) z := (twice hF).contDiffAt.const_smul (4:ℝ)
    rw [H,(hc.laplacian_add_nhds
      (twice hb).contDiffAt).eq_of_nhds,Pi.add_apply,laplacian_smul _ (twice hF).contDiffAt,
      smul_eq_mul]
    ring
  have h := positive_test ha (lift_region _)
  simp_rw [H'] at h
  rw [integral_add ((test_mul residual_integrable (lap_cont hF)).const_mul 4)
    (test_mul residual_integrable (lap_cont hb)),integral_const_mul,positive_test hb (lift_region _),
    add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

end DiskDet.DiameterGreen
