import DiskDet.CriticalSplit
import DiskDet.DiskFromCutoffs
import DiskDet.LocalDual

/-! # The disk split in local negative Sobolev topology
For the unit-length chart, convergence of the field and its boundary
measure already implies joint convergence of the separated components.
The test moments then recover the weak limit needed in Appendix C.
-/
open Filter MeasureTheory Topology TopologicalSpace
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace DiskDet.Sobolev
noncomputable section
namespace NearCritical
open ModeChange ModeChange.TranslationTail
attribute [local instance] boundarySecondCountable boundaryBorel

abbrev Chart := LocalDual × ProbabilityMeasure TranslationTail.Boundary

def localModes (p : ℝ × Chart) : Record :=
  ((fun j => p.1 * localRead (moment j) p.2.1),p.2.2)

theorem continuous_localModes : Continuous localModes := by
  exact Continuous.prodMk (continuous_pi fun j =>
    continuous_fst.mul ((localRead (moment j)).continuous.comp
      (continuous_fst.comp continuous_snd))) (continuous_snd.comp continuous_snd)

def modesLaw (β : ℝ) (ρ : ProbabilityMeasure Chart) : ProbabilityMeasure Record :=
  ((diracProba (1 / boundaryCharge β)).prod ρ).map continuous_localModes.measurable.aemeasurable

theorem modesLaw_limit {β : ℕ → ℝ} {ρ : ℕ → ProbabilityMeasure Chart}
    {ν : ProbabilityMeasure Chart} (hβ : Tendsto β atTop (𝓝 2)) (hr : Tendsto ρ atTop (𝓝 ν)) :
    Tendsto (fun i => modesLaw (β i) (ρ i)) atTop (𝓝 (modesLaw 2 ν)) := by
  have hq : Tendsto (fun i => boundaryCharge (β i)) atTop (𝓝 (boundaryCharge 2)) :=
    (tendsto_const_nhds.div hβ (by norm_num)).add (hβ.div_const 2)
  have ht : Tendsto (fun i => 1 / boundaryCharge (β i)) atTop (𝓝 (1 / boundaryCharge 2)) :=
    tendsto_const_nhds.div hq (by norm_num [boundaryCharge])
  apply ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ _ continuous_localModes
  exact (ProbabilityMeasure.continuous_prod.tendsto _).comp
    (((continuous_diracProba.tendsto _).comp ht).prodMk_nhds hr)

variable (B : SmoothBasis)

/-- Proposition 3.2, critical passage. The convergence premise is on the
observed field and boundary. The conclusion recovers the independent
global bulk jointly with the local harmonic remainder and the boundary. -/
theorem local_split {ρ : ℕ → ProbabilityMeasure Chart} {μ : ProbabilityMeasure Chart}
    (hs : ∀ i, ∀ᵐ z ∂(ρ i).toMeasure, LocalHarmonic z.1)
    (h : Tendsto (fun i => combined B localCode (ρ i)) atTop (𝓝 μ)) :
    ∃ ν : ProbabilityMeasure Chart,
      (∀ᵐ z ∂ν.toMeasure, LocalHarmonic z.1) ∧
      μ.toMeasure.map (split B localCode localCoefficient) =
        (gaussianLaw B.e).toMeasure.prod ν.toMeasure ∧
      μ = combined B localCode ν ∧ Tendsto ρ atTop (𝓝 ν) ∧
      Tendsto (fun i => (gaussianLaw B.e).prod (ρ i)) atTop
        (𝓝 ((gaussianLaw B.e).prod ν)) := by
  have hh (i : ℕ) : ∀ᵐ z ∂(ρ i).toMeasure, z.1 ∈ harmonicSet localCoefficient :=
    (hs i).mono fun z hz => (localHarmonic_iff _).mp hz
  obtain ⟨ν,hν,he,hr⟩ := joint_split B localCoefficient_code hh h
  exact ⟨ν,hν.mono fun z hz => (localHarmonic_iff _).mpr hz,he,hr⟩

/-- Critical chart law and C.1 from the subcritical approximation and
convergence of the unseparated pair in the same three-point chart. -/
theorem critical_chart {ρ : ℕ → ProbabilityMeasure Chart} {μ : ProbabilityMeasure Chart}
    {β : ℕ → ℝ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (hβ : Tendsto β atTop (𝓝 2))
    (hs : ∀ i, ∀ᵐ z ∂(ρ i).toMeasure, LocalHarmonic z.1)
    (h : Tendsto (fun i => combined B localCode (ρ i)) atTop (𝓝 μ))
    (hc : ∀ i, Change.SubcriticalLaw (β i) (modesLaw (β i) (ρ i))) :
    ∃ ν : ProbabilityMeasure Chart,
      μ = combined B localCode ν ∧ Change.ChartLaw 2 (modesLaw 2 ν) ∧
      Formula (modesLaw 2 ν).toMeasure ζ 2 2 (-1) := by
  obtain ⟨ν,_,_,he,hr,_⟩ := local_split B hs h
  have ht := modesLaw_limit hβ hr
  exact ⟨ν,he,Or.inr ⟨rfl,β,_,hβ,ht,hc⟩,
    critical_formula ζ hβ ht fun i => (hc i).translation hζ⟩

end NearCritical

end
end DiskDet.Sobolev
