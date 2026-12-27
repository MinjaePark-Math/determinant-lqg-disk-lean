import DiskDet.InverseLayers
import DiskDet.InsertedBias

/-! # All negative moments of the three-point radial perimeter -/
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

open DiskDet.GaussianDistance

def floorFactor (a : ℝ) := (2:ℝ) ^ (-(a^2/2))

theorem floor_pos (a : ℝ) : 0 < floorFactor a := Real.rpow_pos_of_pos (by norm_num) _

theorem perimeter_floor (a : ℝ) (μ : Measure Boundary) [NoAtoms μ]
    (hfin : Insert.rawLength a μ univ < ⊤) :
    floorFactor a * μ.real univ ≤ (Insert.rawLength a μ univ).toReal := by
  have hh : ENNReal.ofReal (floorFactor a) * μ univ ≤ Insert.rawLength a μ univ := by
    rw [Insert.rawLength,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [Insert.three_null (Complex.isPrimitiveRoot_exp 3 (by decide)) μ] with z hz
    apply ENNReal.ofReal_le_ofReal
    apply Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hz) _ (by exact neg_nonpos.mpr (by positivity))
    have h := norm_sub_le (1:ℂ) (z.val^3)
    rw [norm_one,norm_pow,z.property,one_pow] at h
    linarith
  have ht := ENNReal.toReal_mono hfin.ne hh
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (floor_pos a).le] at ht

theorem inverse_perimeter {a r : ℝ} (ha : 0 < a) (ha' : a < 2) (hr : 0 < r)
    {s : ℕ → ℕ} {C : (ℕ → ℝ) → FiniteMeasure Boundary}
    (hs : Tendsto s atTop atTop)
    (hm : Measurable (fun x => (C x : Measure Boundary)))
    (hl : ∀ᵐ x ∂Pstd, Tendsto (fun i => approx a (s i) x) atTop (𝓝 (C x)))
    (hf : ∀ᵐ x ∂Pstd, (C x : Measure Boundary).support = univ) :
    Integrable (fun x => (Insert.perimeter a C x).toReal ^ (-r)) Pstd := by
  obtain ⟨H,hH,hb⟩ := limit_tail ha ha' (show 0 < r+1 by positivity) hs hm hl
  have hfin := Insert.finite_raw (Complex.isPrimitiveRoot_exp 3 (by decide)) ha ha' hs hm hl
  let c := floorFactor a
  have hmeas := (Insert.perimeter_meas a hm).ennreal_toReal.pow_const (-r)
  apply (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
    (ae_of_all _ fun _ => Real.rpow_nonneg ENNReal.toReal_nonneg _)).mp
  have he : ∀ᵐ x ∂Pstd, ENNReal.ofReal ((Insert.perimeter a C x).toReal ^ (-r)) ≤
      chargeAt c r 0 + ∑' k, layerCost C c r k x := by
    filter_upwards [hf,hfin,no_atoms_of_weak_limit ha ha' hs hl] with x hx hfx hna
    let z : Boundary := ⟨1,norm_one⟩
    have hz : z ∈ (C x : Measure Boundary).support := by simp [hx]
    have hp := (Measure.mem_support_iff_forall z).mp hz univ univ_mem
    exact power_majorant (floor_pos a) hr x hp (perimeter_floor a _ (measure_lt_top _ _))
  apply ne_top_of_le_ne_top _ (lintegral_mono_ae he)
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,layer_mean hm c r hH hb⟩

end LowerTail

end Barrier

end Chart
end DiskDet.Sobolev


