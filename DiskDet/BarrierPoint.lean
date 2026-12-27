import DiskDet.BarrierPairs

/-! # An arbitrary mark cannot capture all the truncated mass -/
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

def halfE := ENNReal.ofReal (1/2)
def twoE := ENNReal.ofReal 2
def farFactor (l : ℕ) := ENNReal.ofReal (((delta l / 2)^2)⁻¹)

theorem near_ineq {u v : ℝ≥0∞} (h : u*u ≤ v) : u ≤ halfE + twoE * v := by
  by_cases hu : u ≤ halfE
  · exact le_add_right hu
  have he : twoE * halfE = 1 := by
    rw [twoE,halfE,← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  apply le_add_left
  calc
    u = twoE * halfE * u := by rw [he,one_mul]
    _ ≤ twoE * u * u := by gcongr; exact le_of_not_ge hu
    _ = twoE * (u*u) := mul_assoc _ _ _
    _ ≤ twoE * v := by gcongr

def total (a b : ℝ) (l n : ℕ) (x : ℕ → ℝ) := ∫⁻ z, G a b l n x z ∂arcLaw
theorem total_meas (a b : ℝ) (l n : ℕ) : Measurable (total a b l n) :=
  (Gmeas a b l n).lintegral_prod_right

def distanceCost (a : ℝ) (n : ℕ) (x : ℕ → ℝ) (u z : Boundary) :=
  ENNReal.ofReal (W a n x z) * ENNReal.ofReal (‖u.val-z.val‖^2)

theorem point_bound (a b : ℝ) (l n : ℕ) (x : ℕ → ℝ) (u : Boundary) :
    total a b l n x ≤ halfE + twoE * closeMass a b l n x +
      farFactor l * ∫⁻ z, distanceCost a n x u z ∂arcLaw := by
  let f := (arc u (delta l / 2)).indicator (G a b l n x)
  have hg : Measurable (G a b l n x) := by
    change Measurable (Function.uncurry (G a b l n) ∘ (fun z => (x,z)))
    exact (Gmeas a b l n).comp (measurable_const.prodMk measurable_id)
  have hf : Measurable f := hg.indicator (measurable_arc _ _)
  have he (z y : Boundary) : f z * f y ≤ pairs a b l n x z y := by
    unfold f
    by_cases hz : z ∈ arc u (delta l / 2)
    · by_cases hy : y ∈ arc u (delta l / 2)
      · rw [indicator_of_mem hz,indicator_of_mem hy]
        change ‖z.val-u.val‖ ≤ _ at hz
        change ‖y.val-u.val‖ ≤ _ at hy
        have h : ‖z.val-y.val‖ ≤ delta l := by
          rw [norm_sub_rev] at hy
          linarith [norm_sub_le_norm_sub_add_norm_sub z.val u.val y.val]
        rw [pairs,if_pos h]
      · simp [indicator_of_notMem hy]
    · simp [indicator_of_notMem hz]
  have hpair : (∫⁻ z, f z ∂arcLaw) * (∫⁻ z, f z ∂arcLaw) ≤ closeMass a b l n x := by
    rw [← lintegral_mul_const _ hf]
    apply lintegral_mono
    intro z
    dsimp only
    rw [← lintegral_const_mul _ hf]
    exact lintegral_mono (he z)
  have hb (z : Boundary) : G a b l n x z ≤ f z + farFactor l * distanceCost a n x u z := by
    by_cases hz : z ∈ arc u (delta l / 2)
    · unfold f
      rw [indicator_of_mem hz]
      exact le_self_add
    apply le_add_left
    apply (G_le a b l n x z).trans
    have hd : delta l / 2 < ‖u.val-z.val‖ := by rw [norm_sub_rev]; exact lt_of_not_ge hz
    have hp := delta_pos l
    have hmul : 1 ≤ ((delta l/2)^2)⁻¹ * ‖u.val-z.val‖^2 := by
      rw [le_inv_mul_iff₀ (by positivity),mul_one]
      exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr hd.le
    rw [farFactor,distanceCost,mul_left_comm,← ENNReal.ofReal_mul (by positivity)]
    exact le_mul_of_one_le_right' (by simpa using ENNReal.ofReal_le_ofReal hmul)
  apply le_trans (lintegral_mono (μ := arcLaw) hb)
  rw [lintegral_add_left hf,lintegral_const_mul' _ _ (show farFactor l ≠ ⊤ from ENNReal.ofReal_ne_top)]
  exact add_le_add (near_ineq hpair) le_rfl

end Barrier

end Chart
end DiskDet.Sobolev

