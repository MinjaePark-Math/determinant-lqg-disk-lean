import DiskDet.ForecastRecord
import DiskDet.RetainedCluster

/-! # Two choices of boundary after weighting a critical cluster -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
noncomputable section
namespace DiskDet.Sobolev.Change

open ModeChange ModeChange.TranslationTail Chart.Barrier
open Chart.Barrier.Shift
attribute [local instance] boundarySecondCountable boundaryBorel

namespace Retained
open SequenceLaw Gaussian Translation


open ThreePoint Forecast Subcritical

/-- One subsequence, before choosing any target, basis or length. It works
for both the original and reconstructed boundary observations. -/
theorem joint_cluster {β : ℕ → ℝ} (h : ∀ n, β n ∈ Ioo (0:ℝ) 2)
    (hl : Tendsto β atTop (𝓝 2)) :
    ∃ (ρ : ProbabilityMeasure Record) (s : ℕ → ℕ), StrictMono s ∧
      Tendsto (fun n => radialRecord (h (s n))) atTop (𝓝 ρ) ∧
      ∀ (B : SmoothBasis) (a b : Charges) (ζ : ℂ),
        IsPrimitiveRoot ζ 3 → a.β = 2 → a.r = 2 → b.r = boundaryCharge b.β →
        ∀ hb : b.β ∈ Ioo (0:ℝ) 2,
          Recorded B energyDet ζ a b ρ.toMeasure (-1) hb ∧
          ∀ L : ℝ≥0, 0 < L → Reconstructed B L energyDet ζ a b ρ.toMeasure (-1) hb := by
  obtain ⟨ρ,s,hs,hc,_,_⟩ := critical_records h hl
  refine ⟨ρ,s,hs,hc,?_⟩
  intro B a b ζ hζ ha hr hrb hb
  have ht := hl.comp hs.tendsto_atTop
  have d := cluster_admissible (fun i => h (s i)) ht hc ha hr hζ
  refine ⟨critical_source B hb hrb (fun i => h (s i)) ht hc ha hr hζ,?_⟩
  exact fun L _ => cross_record B hb energyDet_formula d hrb L

end Retained

end DiskDet.Sobolev.Change

