import DiskDet.StripMeander

/-! Conditioned Brownian paths on all time grids, and the exact one-sided weak limit criterion. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace DiskDet.DiameterGreen.Grid
open Sobolev Semicircle TripleAction.Strip.Radius TripleAction.Strip.Radius.Fixed
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
variable (A : SmoothBasis)


local notation "Ω" => FreeSample
variable {a r : ℝ}

namespace Contest
variable {H : ℝ → ℝ} {i j : ℤ} {n : ℕ} {T R : ℝ}


open Direction

open Reconstruct

theorem survival_pos (ha : a ∈ Ioo (0:ℝ) 2) (n : ℕ) : 0 < survival A a n := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (survival_ne A ha)
  let m := n * (k+1) + k
  have he : m+1 = (n+1)*(k+1) := by unfold m; ring
  have hsub : future m ⊆ future n := by
    intro g hg j hj
    have h := hg (j * ((k:ℤ)+1)) (mul_nonneg hj (by positivity))
    have h₀ : tick m (j * ((k:ℤ)+1)) = tick n j := by
      have ht : (m:ℝ)+1 = (n+1:ℝ)*(k+1:ℝ) := by exact_mod_cast he
      rw [tick,tick,ht,Int.cast_mul,Int.cast_add,Int.cast_one,Int.cast_natCast]
      field_simp
    rwa [h₀] at h
  exact lt_of_lt_of_le (pos_of_ne_zero (hk m (by unfold m; omega))) (measure_mono hsub)

def conditioned (ha : a ∈ Ioo (0:ℝ) 2) (n : ℕ) : ProbabilityMeasure Motion :=
  ⟨(survival A a n)⁻¹ • (process A a).restrict (future n),by
    constructor
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel (survival_pos A ha n).ne'
      ((survival_le A a n).trans_lt ENNReal.one_lt_top).ne⟩

theorem conditioned_limit (ha : a ∈ Ioo (0:ℝ) 2) :
    Tendsto (conditioned A ha) atTop
      (𝓝 ((centeredLaw A ha).map plus_meas.aemeasurable)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mpr
  intro F
  refine (conditional_test A ha F).congr' (Eventually.of_forall fun n => ?_)
  unfold conditioned
  simp only [ProbabilityMeasure.coe_mk,lintegral_smul_measure,smul_eq_mul,
    div_eq_mul_inv,mul_comm]

def normHalf (a : ℝ) : ProbabilityMeasure Motion :=
  ⟨(normLaw A a).map plus,Measure.isProbabilityMeasure_map plus_meas.aemeasurable⟩

theorem meander_criterion (ha : a ∈ Ioo (0:ℝ) 2) :
    (centeredLaw A ha).toMeasure = normLaw A a ↔
      Tendsto (conditioned A ha) atTop (𝓝 (normHalf A a)) := by
  rw [half_criterion]
  constructor
  · intro he
    have hh : (centeredLaw A ha).map plus_meas.aemeasurable = normHalf A a := Subtype.ext he
    rw [← hh]
    exact conditioned_limit A ha
  exact fun h => congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique (conditioned_limit A ha) h)

end Contest
end DiskDet.DiameterGreen.Grid
