import DiskDet.CriticalSubsequence
import DiskDet.RadialWeighting

/-! # Translation, correction convergence and weighting at critical cluster points -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
noncomputable section
namespace DiskDet.Sobolev.Change

open ModeChange ModeChange.TranslationTail Chart.Barrier
open Chart.Barrier.Shift
attribute [local instance] boundarySecondCountable boundaryBorel

variable {β : ℕ → ℝ} (h : ∀ n, β n ∈ Ioo (0:ℝ) 2)

/-- Every subcritical sequence approaching two admits a common subsequence
for all mode cutoffs. This does not assert uniqueness of the limit. -/
theorem critical_records (hl : Tendsto β atTop (𝓝 2)) :
    ∃ (P : ProbabilityMeasure Record) (s : ℕ → ℕ), StrictMono s ∧
      Tendsto (fun n => radialRecord (h (s n))) atTop (𝓝 P) ∧
      (∀ ζ : ℂ, IsPrimitiveRoot ζ 3 → Formula P.toMeasure ζ 2 2 (-1)) ∧
      ∀ M : ℕ, TendstoLocallyUniformly
        (fun i => expectedPower (K := 2*M) (radialRecord (h (s i))).toMeasure
          (speed (boundaryCharge (β (s i))) (β (s i))) (power (β (s i))))
        (expectedPower P.toMeasure 2 (-1)) atTop := by
  obtain ⟨P,s,hs,hc⟩ := radial_subsequence h hl
  have ht := hl.comp hs.tendsto_atTop
  exact ⟨P,s,hs,hc,fun _ hζ => cluster_formula (fun i => h (s i)) ht hc hζ,
    cluster_correction (fun i => h (s i)) ht hc⟩

theorem cluster_admissible {P : ProbabilityMeasure Record} (hl : Tendsto β atTop (𝓝 2))
    (hc : Tendsto (fun n => radialRecord (h n)) atTop (𝓝 P))
    {a : Charges} (hcβ : a.β = 2) (hr : a.r = 2) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    Admissible P.toMeasure a ζ (-1) := by
  refine ⟨hζ,?_,?_⟩
  · norm_num [rate,speed,hcβ,hr]
  · have he : rate a = 2 := by norm_num [rate,speed,hcβ,hr]
    rw [hr,he]
    exact cluster_formula h hl hc hζ

/-- From any joint radial cluster at the critical boundary charge to a
subcritical radial target. The functional used here is the Dirichlet energy. -/
theorem from_cluster (B : SmoothBasis) {P : ProbabilityMeasure Record}
    (hl : Tendsto β atTop (𝓝 2)) (hc : Tendsto (fun n => radialRecord (h n)) atTop (𝓝 P))
    {a b : Charges} (hβ : a.β = 2) (ha : a.r = 2) (hb : b.β ∈ Ioo (0:ℝ) 2)
    (hrb : b.r = boundaryCharge b.β) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    RadialConclusion B b hb (reweighted B energyDet ζ a b P.toMeasure
      (radialRecord hb).toMeasure (-1) (power b.β)) :=
  change_disk B energyDet_formula (cluster_admissible h hl hc hβ ha hζ)
    (radial_admissible hb hrb hζ)

end DiskDet.Sobolev.Change

