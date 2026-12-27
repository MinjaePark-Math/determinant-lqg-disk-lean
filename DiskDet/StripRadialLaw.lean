import DiskDet.StripMomentDetermine

/-! Equality in law of the full continuous path seen from the maximum and the negative norm path. -/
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

namespace Crossing
variable {f : Motion} {d x t : ℝ} {k l : ℕ}

namespace Transfer
variable {b c u v : ℝ}

namespace Moments
variable {S : Finset ℝ} {p : ℝ → ℝ}

namespace Shape
open scoped BoundedContinuousFunction

def coeff (k : Key) (s : ℝ) : ℝ := k s

theorem earlier_real (k : Key) (f : space) :
    (earlier k.support (coeff k) f.val).toReal = character k f := by
  change _ = k.prod (fun s n => basis s n f)
  rw [earlier,ENNReal.toReal_prod,Finsupp.prod]
  apply Finset.prod_congr rfl
  intro s _
  rw [weight,ENNReal.toReal_ofReal (exp_pos _).le]
  simp [quad,coeff,basis]

theorem earlier_finite (k : Key) (f : Motion) : earlier k.support (coeff k) f < ∞ := by
  apply ENNReal.prod_lt_top
  exact fun _ _ => ENNReal.ofReal_lt_top

def restrictLaw (μ : Measure Motion) := μ.comap ((↑) : space → Motion)

instance finite_law (μ : Measure Motion) [IsFiniteMeasure μ] : IsFiniteMeasure (restrictLaw μ) := by
  unfold restrictLaw
  infer_instance

theorem lift_law {μ : Measure Motion} (hm : ∀ᵐ f ∂μ, f ∈ space) :
    (restrictLaw μ).map ((↑) : space → Motion) = μ := by
  rw [restrictLaw,map_comap_subtype_coe closed.measurableSet,Measure.restrict_eq_self_of_ae_mem hm]

theorem char_integral {μ : Measure Motion} (hm : ∀ᵐ f ∂μ, f ∈ space) (k : Key) :
    (∫ f, character k f ∂restrictLaw μ) =
      (∫⁻ f, earlier k.support (coeff k) f ∂μ).toReal := by
  have he := earlier_meas k.support (coeff k)
  rw [← integral_toReal he.aemeasurable (Eventually.of_forall (earlier_finite k)),
    ← lift_law hm,integral_map measurable_subtype_coe.aemeasurable he.ennreal_toReal.aestronglyMeasurable]
  simp only [earlier_real,lift_law hm]

theorem half_law (ha : a ∈ Ioo (0:ℝ) 2) :
    (rightLaw A ha).toMeasure = (normHalf A a).toMeasure := by
  have h : restrictLaw (rightLaw A ha).toMeasure = restrictLaw (normHalf A a).toMeasure := by
    apply determine
    intro k hk
    have hp (s) : 0 ≤ coeff k s := Nat.cast_nonneg _
    have hs (s) (hs : s ∈ k.support) : 0 < s :=
      lt_of_not_ge (fun h => Finsupp.mem_support_iff.mp hs (hk s h))
    rw [char_integral (centered_mem A ha),char_integral (norm_mem A a),radial_laplace A ha hp hs]
  exact (lift_law (centered_mem A ha)).symm.trans ((congrArg
    (Measure.map ((↑) : space → Motion)) h).trans (lift_law (norm_mem A a)))

theorem radial_law (ha : a ∈ Ioo (0:ℝ) 2) :
    (centeredLaw A ha).toMeasure = Reconstruct.normLaw A a :=
  (half_criterion A ha).mpr (half_law A ha)

theorem meander_limit (ha : a ∈ Ioo (0:ℝ) 2) :
    Tendsto (conditioned A ha) atTop (𝓝 (normHalf A a)) :=
  (meander_criterion A ha).mp (radial_law A ha)

end Shape

end Moments

end Transfer

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
