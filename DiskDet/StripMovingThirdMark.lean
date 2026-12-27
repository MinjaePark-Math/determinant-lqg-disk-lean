import DiskDet.StripMovingFixedTriple

/-! Adding one perimeter mark to the two fixed insertions. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Strip
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

open Sobolev ModeChange MobiusChart CriticalLocalization PerimeterDraw NearCritical
open UniformEmbedding SequenceLaw TwoCharge CriticalLength
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open scoped BoundedContinuousFunction
namespace Radius
variable {W : Type*} [MeasurableSpace W]

namespace Fixed
open Semicircle Real DiameterGreen DiameterGreen.Grid DiameterGreen.Sampling
variable (A : SmoothBasis) {a b r s : ℝ}
local notation "B" => BoundaryPoint
local notation "Ω" => FreeSample

open FullField

namespace Reconstruct

namespace Moving

open HarmonicMass
local notation "Pstd" => Loops.coordinateLaw 1
variable (c : Sobolev.Chart)

open Metric
local notation "U" => UniformEmbedding.Boundary
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
variable (ha : a ∈ Ioo (0:ℝ) 2)
local notation "V" => (ℕ → ℝ)
local notation "Record" => ((ℕ → ℝ) × Measure U)
open RadialPairMoment

def twice (a : ℝ) (w z : U) := Palm.push a w ∘ Palm.push a z

theorem twice_meas (a : ℝ) (w z : U) : Measurable (twice a w z) :=
  (Palm.push_meas a w).comp (Palm.push_meas a z)

theorem double_eq (a : ℝ) (w z u : U) :
    ENNReal.ofReal (double a w z u) = Palm.factor a z u * Palm.factor a w u := by
  rw [double,ENNReal.ofReal_mul (show 0 ≤ Palm.pair a w u by unfold Palm.pair RadialPairMoment.kernel; positivity),
    mul_comm]
  rfl

theorem twice_measure (a : ℝ) (w z : U) (p : Record) :
    (twice a w z p).2 = inserted a w z p.2 := by
  change (p.2.withDensity (Palm.factor a z)).withDensity (Palm.factor a w) = _
  rw [← withDensity_mul _ (Palm.factor_meas a z) (Palm.factor_meas a w),inserted]
  simp_rw [double_eq]
  rfl

def ordered (w z u : U) := cyclic target (w,z,u)

theorem third_mark {w z : U} (hne : w ≠ z) {F : U × Record → ℝ≥0∞} (hf : Measurable F) :
    Palm.factor a w z * (∫⁻ x, ∫⁻ u, F (u,twice a w z (Palm.record ha.1 ha.2 x))
      ∂(twice a w z (Palm.record ha.1 ha.2 x)).2 ∂Pstd) =
    ∫⁻ u, Palm.density a (ordered w z u) * ∫⁻ x,
      F (u,Palm.insertedAt ha.1 ha.2 (ordered w z u) x) ∂Pstd ∂mCircle := by
  let G : U × Record → ℝ≥0∞ := fun p =>
    Palm.interaction a w z p.1 * F (p.1,twice a w z p.2)
  have hg : Measurable G := ((measurable_const.mul
    ((Palm.factor_meas a w).comp measurable_fst)).mul
    ((Palm.factor_meas a z).comp measurable_fst)).mul
    (hf.comp (measurable_fst.prodMk ((twice_meas a w z).comp measurable_snd)))
  refine Eq.trans ?_ ((Palm.one ha.1 ha.2 hg).trans ?_)
  · rw [← lintegral_const_mul' _ _ (Palm.factor_finite a w z)]
    apply lintegral_congr
    intro x
    rw [twice_measure,inserted,lintegral_withDensity_eq_lintegral_mul _
      (double_meas a w z).ennreal_ofReal (show Measurable (fun u => F (u,twice a w z (Palm.record ha.1 ha.2 x))) from hf.comp measurable_prodMk_right),
      ← lintegral_const_mul' _ _ (Palm.factor_finite a w z)]
    apply lintegral_congr
    intro u
    simp only [Pi.mul_apply,G,Palm.interaction,double_eq]
    ac_rfl
  · have hn (v : U) : ∀ᵐ u ∂mCircle, v ≠ u := by simp [ae_iff]
    apply lintegral_congr_ae
    filter_upwards [hn w,hn z] with u hw hz
    have hd : distinct (w,z,u) := ⟨hne,hw,hz⟩
    rw [← lintegral_const_mul _ (show Measurable (fun x => F (u,Palm.insertedAt ha.1 ha.2 (ordered w z u) x)) from hf.comp (measurable_const.prodMk
      (Palm.insertedAt_meas ha.1 ha.2 (ordered w z u))))]
    apply lintegral_congr
    intro x
    unfold G
    unfold ordered
    rw [← Palm.ordered_factor a target hd]
    exact congrArg (fun p => Palm.interaction a w z u * F (u,p))
      (Palm.sorted_push target hd a (Palm.record ha.1 ha.2 x)).symm

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
