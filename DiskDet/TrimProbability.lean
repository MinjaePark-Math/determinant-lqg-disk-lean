import DiskDet.HeadEnergy

/-! # An event of uniformly positive probability retaining a fixed mass -/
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

namespace LowerTail

open Frostman

def retains (a b d t : ℝ) (l n : ℕ) :=
  regular ∩ {x | cost a b d l n x + ENNReal.ofReal t ≤ massAt a n x}

theorem retains_meas (a b d t : ℝ) (l n : ℕ) : MeasurableSet (retains a b d t l n) :=
  regular_meas.inter
    (measurableSet_le ((cost_meas _ _ _ _ _).add measurable_const) (meas_massAt _ _))

theorem trim_lower {a b d t : ℝ} {l n : ℕ} {x} (hx : x ∈ retains a b d t l n) :
    t ≤ (trim a b d l n x : Measure Boundary).real univ := by
  have h : cost a b d l n x + ENNReal.ofReal t ≤ massAt a n x := hx.2
  have hn : cost a b d l n x ≠ ⊤ :=
    ((le_add_right le_rfl).trans h).trans_lt (measure_lt_top _ _) |>.ne
  have he := h.trans (trim_cost a b d l n x)
  rw [add_comm _ (Frostman.cost _ _ _ _ _ _),ENNReal.add_le_add_iff_left hn] at he
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp he

theorem clipped_retains {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (d t : ℝ) {l n : ℕ} (hl : l ≤ n) {M : ℝ≥0∞} (hM : M ≠ 0) (hfin : M ≠ ⊤) :
    1 ≤ (ENNReal.ofReal t + (lossTail a b l + budget a b d l) + lossTail a b l +
      M⁻¹ * (pairTail a b l + farBound a l)) + M * Pstd (retains a b d t l n) := by
  let A := retains a b d t l n
  have hm : MeasurableSet A := retains_meas _ _ _ _ _ _
  have he : (∫⁻ x, min (massAt a n x) M ∂Pstd) ≤
      (ENNReal.ofReal t + (lossTail a b l + budget a b d l)) + M * Pstd A := by
    have hh : ∀ᵐ x ∂Pstd, min (massAt a n x) M ≤
        ENNReal.ofReal t + cost a b d l n x + A.indicator (fun _ => M) x := by
      filter_upwards [regular_ae] with x hx
      by_cases h : x ∈ A
      · rw [indicator_of_mem h]
        exact le_add_left (min_le_right _ _)
      have hn : ¬ cost a b d l n x + ENNReal.ofReal t ≤ massAt a n x := fun he => h ⟨hx,he⟩
      rw [indicator_of_notMem h,add_zero,add_comm]
      exact (min_le_left _ _).trans (not_le.mp hn).le
    apply (lintegral_mono_ae hh).trans
    rw [lintegral_add_left (measurable_const.add (cost_meas _ _ _ _ _)),
      lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
      lintegral_indicator hm,setLIntegral_const]
    exact add_le_add (add_le_add le_rfl (cost_mean ha hab l n)) le_rfl
  apply (clipped_mass ha hab hl hM hfin).trans
  apply (add_le_add (add_le_add he le_rfl) le_rfl).trans
  rw [add_right_comm _ _ (lossTail a b l),add_right_comm _ (M * Pstd A),
    add_right_comm _ (M * Pstd A)]

theorem retained_prob {a b d : ℝ} (ha : 0 < a) (hab : a < b)
    (hd : 0 < d) (hb : d < 1 - rate a b) :
    ∃ (l : ℕ) (p : ℝ≥0∞), 0 < p ∧ ∀ n ≥ l, p ≤ Pstd (retains a b d (1/2) l n) := by
  have h := (((loss_zero hab).add (budget_zero hd hb)).const_add
    (ENNReal.ofReal (1/2))).add (loss_zero hab)
  simp only [add_zero] at h
  have hsmall : ENNReal.ofReal (1/2) < 1 := by norm_num
  obtain ⟨l,h₁,h₂⟩ := ((h.eventually (gt_mem_nhds hsmall)).and
    ((pair_zero (by linarith : rate a b < 1)).eventually
      (gt_mem_nhds (show (0 : ℝ≥0∞) < ⊤ from bot_lt_top)))).exists
  let T := ENNReal.ofReal (1/2) + (lossTail a b l + budget a b d l) + lossTail a b l
  let U := pairTail a b l + farBound a l
  have hU : U ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ne_of_lt h₂,ENNReal.ofReal_ne_top⟩
  have hc := (ENNReal.Tendsto.mul_const ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hU)).const_add T
  rw [zero_mul,add_zero] at hc
  obtain ⟨m,hm,hpos⟩ := ((hc.eventually (gt_mem_nhds (show T < 1 from h₁))).and
    (eventually_gt_atTop (0:ℕ))).exists
  have hne : (m:ℝ≥0∞) ≠ 0 := by exact_mod_cast hpos.ne'
  have hfin : (m:ℝ≥0∞) ≠ ⊤ := by simp
  let S := T + (m:ℝ≥0∞)⁻¹ * U
  refine ⟨l,(m:ℝ≥0∞)⁻¹ * (1 - S),ENNReal.mul_pos (ENNReal.inv_pos.mpr hfin).ne'
    (tsub_pos_of_lt hm).ne',fun n hl => ?_⟩
  rw [ENNReal.inv_mul_le_iff hne hfin,tsub_le_iff_left]
  exact clipped_retains ha hab d (1/2) hl hne hfin

end LowerTail

end Barrier

end Chart
end DiskDet.Sobolev


