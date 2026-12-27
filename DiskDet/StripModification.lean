import DiskDet.StripMeshLimit

/-! Continuous limits of the radial grid samples on a common conull set. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology NNReal
noncomputable section
namespace DiskDet.DiameterGreen
open Sobolev Semicircle
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

open scoped ENNReal
namespace Grid
variable (A : SmoothBasis)

variable {A} {x : FreeSample} {m n : ℕ} {t s : ℝ}

theorem approx_time (n : ℕ) (t : ℝ) : |t - snap n t| * 16^n ≤ 16 := by
  rw [← abs_of_nonneg (show 0 ≤ (16:ℝ)^n by positivity),← abs_mul,
    sub_mul,snap,tm,div_mul_cancel₀ _ (by positivity),index]
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  linarith [Int.lt_floor_add_one (t*16^n)]

theorem fixed_ae (A : SmoothBasis) (t : ℝ) :
    ∀ᵐ x ∂freeSource, limit A x t = radial A t x := by
  have hs : Summable price := Summable.of_nonneg_of_le (fun _ => (exp_pos _).le)
    (fun n => le_mul_of_one_le_left (show 0 ≤ price n from (exp_pos _).le)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 16))) price_sum
  have hb : (∑' n, freeSource {x | step n ≤ dist (radial A t x) (sample A x n t)}) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_
      (ENNReal.tsum_le_tsum (fun n => distance_tail A n (approx_time n t)))
    rw [ENNReal.tsum_add]
    exact ENNReal.add_ne_top.mpr ⟨hs.tsum_ofReal_ne_top,hs.tsum_ofReal_ne_top⟩
  filter_upwards [ae_eventually_notMem hb,good_path A] with x hx h
  have ht : Tendsto (fun n => sample A x n t) atTop (𝓝 (radial A t x)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds step_zero
      (.of_forall fun _ => dist_nonneg) ?_
    filter_upwards [hx] with n hn
    rw [dist_comm]
    exact (lt_of_not_ge hn).le
  exact tendsto_nhds_unique (h.tends t) ht

theorem full_set (A : SmoothBasis) :
    ∃ E : Set FreeSample, MeasurableSet E ∧ (∀ᵐ x ∂freeSource, x ∈ E) ∧
      ∀ x ∈ E, GoodPath A x := by
  obtain ⟨E,he,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp (good_path A))
  refine ⟨Eᶜ,hm.compl,ae_iff.mpr ?_,fun x hx => by_contra (fun h => hx (he h))⟩
  simpa using hz

end Grid
end DiskDet.DiameterGreen
