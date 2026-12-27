import DiskDet.InsertedBias

/-! # Finite translations of the radial approximation -/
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

theorem std_base : base 1 0 = Pstd := by
  rw [← standard_to_base]
  have he : affine 1 0 = id := by
    funext x j
    simp [affine,mean]
  rw [he,Measure.map_id]

theorem std_shift (n : ℕ) (u : ℕ → ℝ) : (Pstd).map (Subcritical.shift n u) ≪ Pstd := by
  rw [← std_base,gaussian_translation zero_lt_one (Complex.isPrimitiveRoot_exp 3 (by decide))]
  exact withDensity_absolutelyContinuous _ _

theorem standard_qmp (n : ℕ) (u : ℕ → ℝ) :
    Measure.QuasiMeasurePreserving (Subcritical.shift n u) Pstd Pstd :=
  ⟨Subcritical.measurable_shift _ _,std_shift _ _⟩

theorem fourier_add (n : ℕ) (u : ℕ → ℝ) :
    ∀ᵐ x ∂Pstd, ∀ r z, fourier r (Subcritical.shift n u x) z =
      fourier r x z + poly n u (radialPoint r z) := by
  filter_upwards [weighted_ae,(standard_qmp n u).ae weighted_ae] with x hx hxu r z
  have he : dropModes (2*n) (Subcritical.shift n u x) = dropModes (2*n) x := by
    funext j
    by_cases h : 2*n ≤ j
    · simp [dropModes,Subcritical.shift,h,not_lt.mpr h]
    · simp [dropModes,h]
  rw [fourier_split (2*n) hxu,fourier_split (2*n) hx,he]
  have h (j : ℕ) (hj : j ∈ Finset.range (2*n)) :
      Subcritical.shift n u x j * mode j (radialPoint r z) =
      x j * mode j (radialPoint r z) + u j * mode j (radialPoint r z) := by
    rw [Subcritical.shift,if_pos (Finset.mem_range.mp hj),add_mul]
  rw [Finset.sum_congr rfl h,Finset.sum_add_distrib,add_right_comm]
  rfl

def factor (a r : ℝ) (n : ℕ) (u : ℕ → ℝ) (z : Boundary) :=
  ENNReal.ofReal (Real.exp (a/2 * poly n u (r*z.val)))

theorem factor_meas (a r : ℝ) (n : ℕ) (u : ℕ → ℝ) : Measurable (factor a r n u) := by
  have := continuous_poly n u
  unfold factor
  fun_prop

theorem radial_add (a : ℝ) (n : ℕ) (u : ℕ → ℝ) :
    ∀ᵐ x ∂Pstd, ∀ k, (approx a k (Subcritical.shift n u x) : Measure Boundary) =
      (approx a k x : Measure Boundary).withDensity (factor a (R k) n u) := by
  filter_upwards [fourier_add n u] with x hx k
  have hd : Measurable (fun z => ENNReal.ofReal (W a k x z)) :=
    (continuous_density a (Rpos k) (Rlt k) x).measurable.ennreal_ofReal
  change arcLaw.withDensity (fun z => ENNReal.ofReal (W a k (Subcritical.shift n u x) z)) =
    (arcLaw.withDensity (fun z => ENNReal.ofReal (W a k x z))).withDensity _
  rw [← withDensity_mul _ hd (factor_meas _ _ _ _)]
  congr 1
  funext z
  simp only [Pi.mul_apply,Weq,X]
  rw [hx,factor,radialPoint_eq (Rpos k) (Rlt k),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  congr 2
  ring

end Shift

end Barrier

end Chart
end DiskDet.Sobolev

