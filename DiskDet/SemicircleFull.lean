import DiskDet.SemicircleBulk
import DiskDet.SemicircleGaussian

/-! # Gaussian law and covariance of the coupled semicircle averages -/
open ProbabilityTheory MeasureTheory Real Filter Topology
open scoped InnerProductSpace NNReal
noncomputable section
namespace DiskDet.Semicircle
open Sobolev
local notation "Pstd" => Loops.coordinateLaw 1
local notation "H" => Lp ℝ 2 Pstd
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 100000

theorem coupled_gaussian {X Y : H} {v w : ℝ≥0}
    (hx : (Pstd).map X = gaussianReal 0 v) (hy : (Pstd).map Y = gaussianReal 0 w) :
    freeSource.map (fun ω => X ω.1 + Y ω.2) = gaussianReal 0 (v+w) := by
  have hX := (Lp.stronglyMeasurable X).measurable
  have hY := (Lp.stronglyMeasurable Y).measurable
  let F := fun p : ℝ × ℝ => p.1 + p.2
  have hf : Measurable F := measurable_fst.add measurable_snd
  change ((Pstd).prod Pstd).map (F ∘ Prod.map (⇑X) (⇑Y)) = _
  rw [← Measure.map_map hf (hX.prodMap hY),← Measure.map_prod_map _ _ hX hY]
  change Measure.conv ((Pstd).map X) ((Pstd).map Y) = _
  rw [hx,hy,gaussianReal_conv_gaussianReal,zero_add]

theorem component_cov (p : FreeSample → (ℕ → ℝ)) (hp : MeasurePreserving p freeSource Pstd)
    (X Y : H) (hz : (∫ ω, X ω ∂Pstd) = 0) :
    ProbabilityTheory.covariance (fun ω => X (p ω)) (fun ω => Y (p ω)) freeSource = ⟪X,Y⟫_ℝ := by
  have h (v : H) : AEStronglyMeasurable (⇑v) (freeSource.map p) := by
    rw [hp.map_eq]; exact (Lp.memLp _).1
  rw [← covariance_map_fun (h X) (h Y) hp.aemeasurable,hp.map_eq,
    covariance_eq_sub (Lp.memLp _) (Lp.memLp _),hz,zero_mul,sub_zero,L2.inner_def]
  apply integral_congr_ae
  filter_upwards with ω
  simp [RCLike.inner_apply,mul_comm]

variable (B : SmoothBasis) (x : ℝ) {r : ℝ} (hr : 0 < r)

def fullVariance (x : ℝ) {r : ℝ} (hr : 0 < r) :=
  ‖traceVector x hr‖^2 + ‖meanVector x r‖^2

theorem full_gaussian :
    freeSource.map (fullMean B x r) = gaussianReal 0 (fullVariance x hr).toNNReal := by
  rw [fullVariance,Real.toNNReal_add (sq_nonneg _) (sq_nonneg _)]
  exact coupled_gaussian (bulk_gaussian B x hr) (mean_gaussian x hr)

theorem full_covariance (y : ℝ) {s : ℝ} (hs : 0 < s) :
    ProbabilityTheory.covariance (fullMean B x r) (fullMean B y s) freeSource =
      ⟪traceVector x hr,traceVector y hs⟫_ℝ + ⟪meanVector x r,meanVector y s⟫_ℝ := by
  have hp : MeasurePreserving (@Prod.fst (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd :=
    measurePreserving_fst
  have hq : MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd :=
    measurePreserving_snd
  have hb := free_bulk_integral B x r
  have hb' := free_bulk_integral B y s
  have hh : MemLp (harmonicMean x r) 2 freeSource :=
    (Lp.memLp (meanVector x r)).comp_measurePreserving hq
  have hh' : MemLp (harmonicMean y s) 2 freeSource :=
    (Lp.memLp (meanVector y s)).comp_measurePreserving hq
  change ProbabilityTheory.covariance (bulkMean B x r + harmonicMean x r)
    (bulkMean B y s + harmonicMean y s) freeSource = _
  rw [covariance_add_left hb hh (hb'.add hh'),covariance_add_right hb hb' hh',
    covariance_add_right hh hb' hh',(mean_indep_bulkMean B x r y s).covariance_eq_zero hb hh',
    (mean_indep_bulkMean B y s x r).symm.covariance_eq_zero hh hb',add_zero,zero_add]
  unfold bulkMean harmonicMean
  rw [component_cov _ hp _ _ (bulk_zero B x hr),
    component_cov _ hq _ _ (meanVector_centered x hr),bulk_inner B x hr y hs]

theorem full_variance :
    ProbabilityTheory.covariance (fullMean B x r) (fullMean B x r) freeSource =
      fullVariance x hr := by
  rw [full_covariance B x hr x hr,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,fullVariance]

theorem bulk_vanish_fixed (y : ℝ) {t : ℝ} (ht : 0 < t) {s : ℕ → ℝ}
    (hs : ∀ n, 0 < s n) (hu : Tendsto s atTop (𝓝[>] 0)) :
    Tendsto (fun n => ⟪bulkVector B x (s n),bulkVector B y t⟫_ℝ) atTop (𝓝 0) := by
  simp_rw [fun n => bulk_inner B x (hs n) y ht]
  exact trace_weak x _ hs hu

end DiskDet.Semicircle
end
