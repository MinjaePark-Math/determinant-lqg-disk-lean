import DiskDet.InsertedKernel
import DiskDet.CircleShiftLimit

/-! # Translation formula for the actual three-point radial kernel -/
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

namespace Shift

open ModeChange ModeChange.Subcritical
open ModeChange.TranslationTail (poly continuous_poly)

def rimFactor (q a : ℝ) (n : ℕ) (u : ℕ → ℝ) (z : Rim) :=
  ENNReal.ofReal (Real.exp (speed q a * poly n u z.val))

theorem rim_factor (q a : ℝ) (n : ℕ) (u : ℕ → ℝ) :
    factor a 1 n (fun j => q * u j) = rimFactor q a n u ∘ rim := by
  funext z
  have h : poly n (fun j => q * u j) z.val = q * poly n u z.val := by
    unfold poly HarmonicEnergy.polynomial
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  change ENNReal.ofReal (Real.exp (a/2 * poly n (fun j => q * u j) ((↑(1:ℝ) : ℂ)*z.val))) =
    ENNReal.ofReal (Real.exp (speed q a * poly n u z.val))
  rw [Complex.ofReal_one,one_mul,h,speed]
  congr 2
  ring

theorem kernel_covariance {q a : ℝ} (hq : 0 < q)
    {s : ℕ → ℕ} {C : (ℕ → ℝ) → FiniteMeasure Boundary}
    (hs : Tendsto s atTop atTop)
    (hm : Measurable (fun x => (C x : Measure Boundary)))
    (hl : ∀ᵐ x ∂Pstd, Tendsto (fun i => approx a (s i) x) atTop (𝓝 (C x)))
    (n : ℕ) (u : ℕ → ℝ) :
    ∀ᵐ x ∂base q a, insertedKernel q a C hm (Subcritical.shift n u x) =
      (insertedKernel q a C hm x).withDensity (rimFactor q a n u) := by
  have h := inserted_covariance hs hl n (fun j => q * u j)
  have hh := (recover_std hq a).quasiMeasurePreserving.ae h
  have hmeas : Measurable (rimFactor q a n u) := by
    have := continuous_poly n u
    unfold rimFactor
    fun_prop
  filter_upwards [hh] with x hx
  change (Insert.rawLength a (C (inverseAffine q a (Subcritical.shift n u x)))).map rim =
    ((Insert.rawLength a (C (inverseAffine q a x))).map rim).withDensity _
  rw [move_affine,hx,rim_factor,SequenceLaw.map_density_comp _ rim_meas hmeas]

theorem radial_translation {q a : ℝ} (hq : 0 < q) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {s : ℕ → ℕ} {C : (ℕ → ℝ) → FiniteMeasure Boundary}
    (hs : Tendsto s atTop atTop)
    (hm : Measurable (fun x => (C x : Measure Boundary)))
    (hl : ∀ᵐ x ∂Pstd, Tendsto (fun i => approx a (s i) x) atTop (𝓝 (C x)))
    (hp : ∀ᵐ x ∂Pstd, 0 < Insert.perimeter a C x ∧ Insert.perimeter a C x < ⊤)
    (hi : Integrable (Insert.moment a C) Pstd) :
    let P := (KernelLength.data (insertedKernel q a C hm)).law q a (4/a^2 - 2)
    IsProbabilityMeasure P ∧ TranslationTail.Formula P ζ q (speed q a) (4/a^2 - 2) :=
  KernelLength.subcritical_translation _ hq hζ (kernel_good q a C hm hq hp)
    (kernel_covariance hq hs hm hl) (kernel_moment q a C hm hq hi)

end Shift

end Barrier

end Chart
end DiskDet.Sobolev

