import DiskDet.TrimPotential
import DiskDet.HeadEnergy

/-! # Exponential lower bound on radial mass under a deterministic shift -/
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

open DiskDet.GaussianDistance Neumann DiskDet.SequenceLaw

def tilt (a : ℝ) (n : ℕ) (v : Energy) (z : Boundary) := a / 2 * ⟪v,vec n z⟫_ℝ

theorem tilt_cont (a : ℝ) (n : ℕ) (v : Energy) : Continuous (tilt a n v) :=
  continuous_const.mul ((innerSL ℝ v).continuous.comp (vec_cont n))

theorem energy_Jensen {t L a : ℝ} (ht : 0 < t) (ha : 0 < a) (n : ℕ)
    (μ : Measure Boundary) [IsFiniteMeasure μ] (hm : t ≤ μ.real univ)
    (hc : ‖center n μ‖ ≤ L * μ.real univ) (v : Energy) :
    ENNReal.ofReal t * ex (-(a/2 * L * ‖v‖)) ≤ ∫⁻ z, ex (tilt a n v z) ∂μ := by
  have hp := ht.trans_le hm
  have hn : μ univ ≠ 0 := fun hz => by simp [measureReal_def,hz] at hp
  have hi : Integrable (tilt a n v) μ :=
    (tilt_cont a n v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg : Integrable (fun z => Real.exp (tilt a n v z)) μ :=
    (Real.continuous_exp.comp (tilt_cont a n v)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj := convexOn_exp.map_set_average_le Real.continuous_exp.continuousOn isClosed_univ
    hn (measure_ne_top _ _) (ae_of_all _ fun _ => Set.mem_univ _) (integrableOn_univ.mpr hi)
    (integrableOn_univ.mpr hg)
  rw [setAverage_eq,setAverage_eq,smul_eq_mul,smul_eq_mul,Measure.restrict_univ] at hj
  have hv : (∫ z, tilt a n v z ∂μ) = a/2 * ⟪v,center n μ⟫_ℝ := by
    rw [center_inner,← integral_const_mul]
    rfl
  have hb : -(a/2 * L * ‖v‖) ≤ (μ.real univ)⁻¹ * ∫ z, tilt a n v z ∂μ := by
    rw [le_inv_mul_iff₀ hp,hv]
    have h := (neg_le_abs ⟪v,center n μ⟫_ℝ).trans
      ((norm_inner_le_norm (𝕜 := ℝ) v _).trans (mul_le_mul_of_nonneg_left hc (norm_nonneg _)))
    nlinarith [mul_le_mul_of_nonneg_left h ha.le]
  have he := (le_inv_mul_iff₀ hp).mp ((Real.exp_le_exp.mpr hb).trans hj)
  unfold ex
  rw [← ENNReal.ofReal_mul ht.le,← ofReal_integral_eq_lintegral_ofReal hg
    (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le).trans he)

theorem mass_change {m : ℕ} (a : ℝ) (n : ℕ) (x y : Fin m → ℝ) (u : ℕ → ℝ)
    (hx : joinBlocks (x,u) ∈ regular) (hy : joinBlocks (y,u) ∈ regular) :
    massAt a n (joinBlocks (y,u)) =
      ∫⁻ z, ex (tilt a n (move x y) z) ∂(approx a n (joinBlocks (x,u)) : Measure Boundary) := by
  change arcLaw.withDensity (fun z => ENNReal.ofReal (W a n (joinBlocks (y,u)) z)) univ =
      ∫⁻ z, ex (tilt a n (move x y) z) ∂arcLaw.withDensity
        (fun z => ENNReal.ofReal (W a n (joinBlocks (x,u)) z))
  have hm : Measurable (fun z => ENNReal.ofReal (W a n (joinBlocks (x,u)) z)) :=
    (continuous_density a (Rpos n) (Rlt n) (joinBlocks (x,u))).measurable.ennreal_ofReal
  have ht : Measurable (fun z => ex (tilt a n (move x y) z)) :=
    ex_meas.comp (tilt_cont _ _ _).measurable
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    lintegral_withDensity_eq_lintegral_mul _ hm ht]
  apply lintegral_congr
  intro z
  rw [Pi.mul_apply,Weq,Weq,X_change n x y u z hx hy,ex,tilt,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add]
  congr 2
  ring

end LowerTail

end Barrier

end Chart
end DiskDet.Sobolev


