import DiskDet.StripOriginalRecipe

/-! Input C in the fixed disk chart with weak convergence of finite boundary measures. -/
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

namespace Original

open FunctionField HarmonicMass

theorem exists_unique_low (ha : a ∈ Ico (2-1/128:ℝ) 2) :
    ∃! ν, SubcriticalDisk A (interior ha) ν :=
  ⟨_,realizes_low A ha,fun _ h => unique_low A ha h⟩

theorem exists_unique_high : ∃! ν, CriticalDisk A ν :=
  ⟨_,realizes_high A,fun _ h => unique_high A h⟩

/-- This is a limit from the left, so the hypotheses on the subcritical
law only need to hold eventually. In particular there is no hypothesis on
the law at any one prescribed charge below two. -/
theorem from_left {f : ℝ → ProbabilityMeasure Pair} {ν : ProbabilityMeasure Pair}
    (h : ∀ᶠ a in 𝓝[<] (2:ℝ), ∃ ha : a ∈ Ioo (0:ℝ) 2, SubcriticalDisk A ha (f a))
    (hν : CriticalDisk A ν) :
    Tendsto f (𝓝[<] (2:ℝ)) (𝓝 ν) := by
  rw [unique_high A hν]
  apply tendsto_iff_seq_tendsto.mpr
  intro c hc
  obtain ⟨ht,hs⟩ := tendsto_nhdsWithin_iff.mp hc
  have hi := ht.eventually (le_mem_nhds (show (2-1/128:ℝ) < 2 by norm_num))
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((hi.and hs).and (hc.eventually h))
  have hm (n : ℕ) : c (n+N) ∈ Ico (2-1/128:ℝ) 2 := (hN _ (Nat.le_add_left N n)).1
  apply (tendsto_add_atTop_iff_nat N).mp
  refine ((embed_cont.tendsto _).comp
    (disk_limit A hm ((tendsto_add_atTop_iff_nat N).mpr ht)
      (fun n => centered_conditioned A (interior (hm n))))).congr' ?_
  refine Eventually.of_forall fun n => ?_
  obtain ⟨_,he⟩ := (hN (n+N) (Nat.le_add_left N n)).2
  exact (unique_low A (hm n) he).symm

theorem input_C {f : ℝ → ProbabilityMeasure Pair} {ν : ProbabilityMeasure Pair}
    (h : ∀ a, ∀ ha : a ∈ Ioo (0:ℝ) 2, √2 < a → SubcriticalDisk A ha (f a))
    (hν : CriticalDisk A ν) :
    Tendsto f (𝓝[<] (2:ℝ)) (𝓝 ν) := by
  apply from_left A _ hν
  have ht : √2 < (2:ℝ) := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht),
    self_mem_nhdsWithin] with a h₁ h₂
  have ha : a ∈ Ioo (0:ℝ) 2 := ⟨lt_trans (by positivity : (0:ℝ) < √2) h₁,h₂⟩
  exact ⟨ha,h a ha h₁⟩

theorem convergence :
    ∃ (f : ℝ → ProbabilityMeasure Pair) (ν : ProbabilityMeasure Pair),
      (∀ᶠ a in 𝓝[<] (2:ℝ), ∃ ha : a ∈ Ioo (0:ℝ) 2, SubcriticalDisk A ha (f a)) ∧
      CriticalDisk A ν ∧ Tendsto f (𝓝[<] (2:ℝ)) (𝓝 ν) := by
  let f : ℝ → ProbabilityMeasure Pair := fun a =>
    if h : a ∈ Ico (2-1/128:ℝ) 2 then embed (law A h) else embed (critical A)
  have he : ∀ᶠ a in 𝓝[<] (2:ℝ), ∃ ha : a ∈ Ioo (0:ℝ) 2, SubcriticalDisk A ha (f a) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (le_mem_nhds
      (show (2-1/128:ℝ) < 2 by norm_num)),self_mem_nhdsWithin] with a h₁ h₂
    have ha : a ∈ Ico (2-1/128:ℝ) 2 := ⟨h₁,h₂⟩
    rw [show f a = _ from dif_pos ha]
    exact ⟨interior ha,realizes_low A ha⟩
  exact ⟨f,_,he,realizes_high A,from_left A he (realizes_high A)⟩

end Original
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
