import DiskDet.StripJoint
import DiskDet.StripComparison

/-! Local hypotheses imply joint convergence of the original disk
representatives, including the perimeter bias and the field shift. -/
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

namespace Bands
variable {S T : Type} [MeasurableSpace S] [MeasurableSpace T]
local notation "FM" => FiniteMeasure BoundaryPoint

variable {P : Measure S} {Q : Measure T} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {D : ℕ → Bands S T BoundaryPoint} {b : Bands S T BoundaryPoint} {c : ℕ → ℝ} {M : ℝ≥0∞}
    {G : ℕ → S × T → LocalDual} {F : S × T → LocalDual}

structure Coupling (P : Measure S) (Q : Measure T) (M : ℝ≥0∞) (c : ℕ → ℝ)
    (D : ℕ → Bands S T BoundaryPoint) (b : Bands S T BoundaryPoint)
    (G : ℕ → S × T → LocalDual) (F : S × T → LocalDual) : Prop where
  budget : M ≠ ∞
  lower : ∀ n, 1 ≤ c n
  upper : ∀ n, c n < 2
  near : ∀ n, 16/7 ≤ (c n)^2
  limit : Tendsto c atTop (𝓝 2)
  estimate : ∀ n, (D n).Estimate P Q M
  endpoint : b.Estimate P Q M
  positive : ∀ n, ∀ᵐ y ∂P, ∃ k, (D n).lateral k y ≠ 0
  nonzero : ∀ᵐ y ∂P, ∃ k, b.lateral k y ≠ 0
  field : ∀ n, Measurable (G n)
  critical : Measurable F
  localField : InProbability (P.prod Q) G F
  windows : ∀ N, InProbability (P.prod Q) (fun n => (D n).window (c n) N) (b.window 2 N)

namespace Coupling
variable (h : Coupling P Q M c D b G F)
include h

theorem admissible (n : ℕ) :
    Valid (c n) (records ((D n).joint (c n) P Q (h.field n))) :=
  (D n).valid (c n) P Q (h.field n) h.budget (h.lower n) (h.upper n).le (h.near n)
    (h.estimate n) (h.positive n)

theorem endpoint_positive :
    ∀ᵐ z ∂(b.joint 2 P Q h.critical).toMeasure, finite z.2 ≠ 0 :=
  b.joint_positive 2 P Q h.critical (b.finite_ae 2 P Q (by norm_num) h.endpoint h.budget)
    h.nonzero

theorem raw_convergence :
    Tendsto (fun n => (D n).joint (c n) P Q (h.field n)) atTop (𝓝 (b.joint 2 P Q h.critical)) := by
  have hl := full_length h.budget h.lower h.estimate
    (b.finite_ae 2 P Q (by norm_num) h.endpoint h.budget) h.windows
  exact weak_limit (⟨P.prod Q,inferInstance⟩ : ProbabilityMeasure (S × T))
    (fun n => (h.field n).prodMk ((D n).total_meas (c n))) (h.critical.prodMk (b.total_meas 2))
    (pair_limit _ h.localField hl)

theorem original_chart :
    Tendsto (fun n => disk (h.admissible n)) atTop
      (𝓝 (disk (valid_two (records_positive h.endpoint_positive)))) :=
  original_limit (p := 3/4) (M := (∑' k, cost M k).toReal)
    (fun n => ⟨lt_of_lt_of_le zero_lt_one (h.lower n),(h.upper n).le⟩)
    h.limit h.admissible h.raw_convergence h.endpoint_positive (by norm_num)
    (Eventually.of_forall fun n => (D n).joint_moment (c n) P Q (h.field n) h.budget
      (h.lower n) (h.estimate n))

theorem selected_limit (hd : ∀ᵐ y ∂P, ∀ k, NoAtoms (b.lateral k y)) :
    Tendsto (fun n => representative target (weyl_meas target) (c n) (disk (h.admissible n)))
      atTop (𝓝 (representative target (weyl_meas target) 2
        (disk (valid_two (records_positive h.endpoint_positive))))) := by
  exact representative_limit target h.limit h.original_chart
    (critical_diffuse _ (b.normalized_diffuse 2 P Q h.critical
      (b.finite_ae 2 P Q (by norm_num) h.endpoint h.budget) h.nonzero hd))

end Coupling
end Bands
end Radius
end DiskDet.TripleAction.Strip
