import DiskDet.StripMovingEndpoint

/-! Proposition 3.2 for the chart selected from the original law and every subcritical sequence. -/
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

local notation "Cht" => NearCritical.Chart
open Rechart

open Palm.MarkLimit.Block

open Sobolev.Change
variable (h : a ∈ Ioc (0:ℝ) 2)

theorem harmonic_part : ∀ᵐ z ∂(harmonicFamily A h).toMeasure, LocalHarmonic z.1 :=
  centered_harmonic _ _ (family_harmonic A h)

theorem recover_parts :
    (threePoint A h).toMeasure.map (code A localCoefficient) = SequenceLaw.source 1 ∧
    (threePoint A h).toMeasure.map (split A localCode localCoefficient) =
      (gaussianLaw A.e).toMeasure.prod (harmonicFamily A h).toMeasure := by
  rw [disk_split A h]
  exact recover_joint A localCoefficient_code ((harmonic_part A h).mono fun _ hz =>
    (localHarmonic_iff _).mp hz)

theorem harmonic_limit {c : ℕ → ℝ} (hc : ∀ n, c n ∈ Ioo (0:ℝ) 2)
    (ht : Tendsto c atTop (𝓝 2)) :
    Tendsto (fun n => centered (c n) (criticalScale (c n))
      (harmonicFamily A ⟨(hc n).1,(hc n).2.le⟩)) atTop
      (𝓝 (harmonicFamily A (show (2:ℝ) ∈ Ioc (0:ℝ) 2 from ⟨two_pos,le_rfl⟩))) := by
  have he (n : ℕ) : centered (c n) (criticalScale (c n))
      (harmonicFamily A ⟨(hc n).1,(hc n).2.le⟩) =
      centered (c n) (Semicircle.stretch (c n) 0)
        (Palm.nearChart (hc n).1 (hc n).2) := by
    rw [harmonicFamily,unitFamily,dif_pos (hc n).2,Palm.nearChart,
      center_twice _ (criticalScale_pos (hc n).2) (stretch_pos _ _),
      center_twice _ (stretch_pos _ _) (criticalScale_pos (hc n).2),mul_comm]
  simp_rw [he]
  rw [harmonicFamily,unitFamily,dif_neg (lt_irrefl (2:ℝ))]
  exact shift_limit ht (criticalChart_limit A (fun i => (hc i).1) (fun i => (hc i).2) ht)

theorem joint_limit {c : ℕ → ℝ} (hc : ∀ n, c n ∈ Ioo (0:ℝ) 2)
    (ht : Tendsto c atTop (𝓝 2)) :
    Tendsto (fun n => (gaussianLaw A.e).prod (centered (c n) (criticalScale (c n))
      (harmonicFamily A ⟨(hc n).1,(hc n).2.le⟩))) atTop
      (𝓝 ((gaussianLaw A.e).prod
        (harmonicFamily A (show (2:ℝ) ∈ Ioc (0:ℝ) 2 from ⟨two_pos,le_rfl⟩)))) :=
  ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    (tendsto_const_nhds.prodMk_nhds (harmonic_limit A hc ht))

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
