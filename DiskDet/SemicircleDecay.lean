import DiskDet.SemicircleStrip
import DiskDet.SemicircleFull
import DiskDet.SemicircleRegularity

/-! # Decay of the two-arc Dirichlet covariance in spatial L² -/
open MeasureTheory Real Filter Topology Set
open scoped InnerProductSpace
noncomputable section
namespace DiskDet.Semicircle
open Sobolev
local notation "P" => ℝ × ℝ
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000

variable (R : ℝ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)

def dirPair {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (z : P) :=
  ⟪traceVector z.1 hr,traceVector z.2 hs⟫_ℝ

theorem dirPair_meas : Measurable (dirPair hr hs) := by
  obtain ⟨B⟩ := has_smooth_basis
  let U := fun (n : ℕ) (z : P) => ∑ j ∈ Finset.range n,
    traceValue z.1 r (B.e j) * traceValue z.2 s (B.e j)
  have hm (n) : Measurable (U n) := by
    apply Finset.measurable_sum
    intro j _
    exact ((trace_meas (r := r) (B.e j)).comp measurable_fst).mul
      ((trace_meas (r := s) (B.e j)).comp measurable_snd)
  apply measurable_of_tendsto_metrizable' atTop hm
  exact tendsto_pi_nhds.mpr fun z => (coeff_sum z.1 hr B z.2 hs).tendsto_sum_nat

theorem dirPair_bound (p : P) : ‖dirPair hr hs p‖ ≤ traceConst ^ 2 := by
  rw [dirPair,sq]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul (vector_bound _ hr) (vector_bound _ hs) (norm_nonneg _)
      (by unfold traceConst; positivity))

local instance : IsFiniteMeasure (area R) := by unfold area;infer_instance

theorem dirPair_mem : MemLp (dirPair hr hs) 2 (area R) :=
  MemLp.of_bound (dirPair_meas hr hs).aestronglyMeasurable _
    (ae_of_all _ (dirPair_bound hr hs))

theorem dirPair_sq :
    (∫ p, dirPair hr hs p ^ 2 ∂area R) ≤
      (segment R).real univ * (2*r*traceConst^2*traceConst^2) := by
  have hi := (dirPair_mem R hr hs).integrable_sq
  rw [area,integral_prod_symm _ hi,← smul_eq_mul,← integral_const]
  apply integral_mono hi.integral_prod_right (integrable_const _)
  intro y
  simp only [dirPair,trace_inner]
  exact (traceMap_integral_bound R hr (traceVector y hs)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (vector_bound y hs) _)
      (by positivity))

variable {u v : ℕ → ℝ} (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n)

theorem dirPair_vanish (ht : Tendsto u atTop (𝓝[>] 0)) :
    Tendsto (fun n => ∫ z, dirPair (hu n) (hv n) z ^ 2 ∂area R) atTop (𝓝 0) := by
  have h := (((((tendsto_nhdsWithin_iff.mp ht).1.const_mul 2).mul_const
    (traceConst^2)).mul_const (traceConst^2)).const_mul ((segment R).real univ))
  simp only [mul_zero,zero_mul] at h
  exact squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _)
    (fun n => dirPair_sq R (hu n) (hv n)) h

theorem dirPair_subseq (ht : Tendsto u atTop (𝓝[>] 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ z ∂area R,
      Tendsto (fun i => dirPair (hu (k i)) (hv (k i)) z) atTop (𝓝 0) := by
  let Y := fun n => (dirPair_mem R (hu n) (hv n)).toLp _
  have he (n) : ⇑(Y n) =ᵐ[area R] dirPair (hu n) (hv n) :=
    (dirPair_mem R (hu n) (hv n)).coeFn_toLp
  have hn (n) : ‖Y n‖^2 = ∫ z, dirPair (hu n) (hv n) z^2 ∂area R := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he n] with z hz
    rw [hz]
    simp [RCLike.inner_apply,sq]
  have hl : Tendsto Y atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    have h := dirPair_vanish R hu hv ht
    simp_rw [← hn] at h
    simpa only [sqrt_sq (norm_nonneg _),sqrt_zero] using h.sqrt
  obtain ⟨k,hk,hk'⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  refine ⟨k,hk,?_⟩
  filter_upwards [hk',ae_all_iff.mpr he,Lp.coeFn_zero ℝ 2 (area R)] with z hz ha hb
  simpa only [ha,hb,Pi.zero_apply] using hz

end DiskDet.Semicircle
end
