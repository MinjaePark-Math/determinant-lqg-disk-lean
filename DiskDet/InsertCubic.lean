import DiskDet.InsertPoint
import DiskDet.ThreeDistances

/-! # The three-point insertion has finite mass throughout the subcritical range -/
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

namespace Insert

/-- The boundary density in the three-point chart. The real power has
value zero at each mark for every strictly positive exponent. -/
def jac (a : ℝ) (z : Boundary) := ENNReal.ofReal (‖1 - z.val^3‖ ^ (-(a^2/2)))

def rawLength (a : ℝ) (μ : Measure Boundary) := μ.withDensity (jac a)

theorem jac_meas (a : ℝ) : Measurable (jac a) := by
  unfold jac
  fun_prop

theorem jac_zero {a : ℝ} (ha : 0 < a) {z : Boundary} (hz : z.val^3 = 1) : jac a z = 0 := by
  rw [jac,hz,sub_self,norm_zero,Real.zero_rpow (neg_ne_zero.mpr (by positivity : 0 < a^2/2).ne'),
    ENNReal.ofReal_zero]

theorem singular_meas (p : ℝ) (y : Boundary) : Measurable (singular p y) := by
  unfold singular
  fun_prop

theorem jac_dom {a : ℝ} (ha : 0 < a) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (z : Boundary) :
    let h := hζ.norm'_eq_one (by decide)
    jac a z ≤ singular (a^2/2) ⟨1,norm_one⟩ z +
      singular (a^2/2) ⟨ζ,h⟩ z + singular (a^2/2) ⟨ζ^2,by rw [norm_pow,h,one_pow]⟩ z := by
  dsimp only
  by_cases he : z.val^3 = 1
  · rw [jac_zero ha he]
    exact zero_le _
  have h (y : Boundary) (hy : y.val^3 = 1) (hd : ‖z.val-y.val‖ ≤ ‖1-z.val^3‖) :
      jac a z ≤ singular (a^2/2) y z := by
    have hn : 0 < ‖z.val-y.val‖ := norm_pos_iff.mpr
      (sub_ne_zero.mpr fun e => he (e ▸ hy))
    rw [jac,singular,Subtype.dist_eq,dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hn hd
      (neg_nonpos.mpr (by positivity)))
  have hn := hζ.norm'_eq_one (by decide)
  let u : Boundary := ⟨1,norm_one⟩
  let v : Boundary := ⟨ζ,hn⟩
  let w : Boundary := ⟨ζ^2,by rw [norm_pow,hn,one_pow]⟩
  have hw : w.val^3 = 1 := by
    change (ζ^2)^3 = 1
    rw [← pow_mul,mul_comm 2 3,pow_mul,hζ.pow_eq_one,one_pow]
  rcases nearest hζ z.property with h₁ | h₂ | h₃
  · exact le_add_right (le_add_right (h u (one_pow 3) h₁))
  · exact le_add_right (le_add_left (h v hζ.pow_eq_one h₂))
  · exact le_add_left (h w hw h₃)

theorem jac_positive {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (a : ℝ)
    (μ : Measure Boundary) [NoAtoms μ] : ∀ᵐ z ∂μ, jac a z ≠ 0 := by
  filter_upwards [three_null hζ μ] with z hz
  exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _)).ne'

theorem finite_raw {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) {a : ℝ} (ha : 0 < a) (ha' : a < 2)
    {C : (ℕ → ℝ) → FiniteMeasure Boundary} {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (hm : Measurable (fun x => (C x : Measure Boundary)))
    (hl : ∀ᵐ x ∂Pstd, Tendsto (fun i => approx a (s i) x) atTop (𝓝 (C x))) :
    ∀ᵐ x ∂Pstd, IsFiniteMeasure (rawLength a (C x)) := by
  have h := hζ.norm'_eq_one (by decide)
  let u : Boundary := ⟨1,norm_one⟩
  let v : Boundary := ⟨ζ,h⟩
  let w : Boundary := ⟨ζ^2,by rw [norm_pow,h,one_pow]⟩
  filter_upwards [single_mark ha ha' hs hm hl u,single_mark ha ha' hs hm hl v,
    single_mark ha ha' hs hm hl w] with x hu hv hw
  constructor
  rw [rawLength,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  apply (lintegral_mono (μ := (C x : Measure Boundary)) (jac_dom ha hζ)).trans_lt
  rw [lintegral_add_right _ (singular_meas _ w),lintegral_add_right _ (singular_meas _ v)]
  exact lt_top_iff_ne_top.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hu,hv⟩,hw⟩)

end Insert

end Barrier

end Chart
end DiskDet.Sobolev

