import DiskDet.RecordTight

/-! # Critical subsequential limits of the explicit radial probability records -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
noncomputable section
namespace DiskDet.Sobolev.Change

open ModeChange ModeChange.TranslationTail Chart.Barrier
open Chart.Barrier.Shift
attribute [local instance] boundarySecondCountable boundaryBorel

open DiskDet.WeakCompactness

variable {β : ℕ → ℝ} (h : ∀ n, β n ∈ Ioo (0:ℝ) 2)

theorem radial_subsequence (hl : Tendsto β atTop (𝓝 2)) :
    ∃ (P : ProbabilityMeasure Record) (s : ℕ → ℕ), StrictMono s ∧
      Tendsto (fun n => radialRecord (h (s n))) atTop (𝓝 P) := by
  letI := record_polish
  exact prokhorov (fun n => radialRecord (h n)) (radial_tight h hl)

theorem cluster_formula {P : ProbabilityMeasure Record} (hl : Tendsto β atTop (𝓝 2))
    (hc : Tendsto (fun n => radialRecord (h n)) atTop (𝓝 P))
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    Formula P.toMeasure ζ 2 2 (-1) :=
  critical_formula ζ hl hc (fun n => radial_formula (h n) hζ)

theorem cluster_correction {P : ProbabilityMeasure Record} (hl : Tendsto β atTop (𝓝 2))
    (hc : Tendsto (fun n => radialRecord (h n)) atTop (𝓝 P)) (M : ℕ) :
    TendstoLocallyUniformly
      (fun i => expectedPower (K := 2*M) (radialRecord (h i)).toMeasure
        (speed (boundaryCharge (β i)) (β i)) (power (β i)))
      (expectedPower P.toMeasure 2 (-1)) atTop := by
  have hζ := Complex.isPrimitiveRoot_exp 3 (by decide)
  exact critical_density_limit _ M hζ (fun i => (h i).1) hl hc (fun i => radial_formula (h i) hζ)

end DiskDet.Sobolev.Change

