import DiskDet.UniformHarmonic

/-! # Joint convergence in planar L² and weak convergence of the unit length -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
noncomputable section
namespace DiskDet.Sobolev.Change

open ModeChange ModeChange.TranslationTail Chart.Barrier
open Chart.Barrier.Shift
attribute [local instance] boundarySecondCountable boundaryBorel

namespace NearCritical
open SequenceLaw Gaussian Translation


open HarmonicMass

abbrev Planar := Plane × ProbabilityMeasure Boundary

local instance planeMeas : MeasurableSpace Plane := borel _
local instance planeBorel : BorelSpace Plane := ⟨rfl⟩
local instance planeCountable : SecondCountableTopology Plane := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  exact Lp.SecondCountableTopology

def coupled (w : Record) : Planar := (harmonic w,w.2)
def approx (m : ℕ) (w : Record) : Planar := (trunc m w,w.2)

theorem coupled_meas : Measurable coupled :=
  ((Readout.measurable_field id planeMode).comp measurable_fst).prodMk measurable_snd

theorem approx_cont (m : ℕ) : Continuous (approx m) :=
  (trunc_cont m).prodMk continuous_snd

def planarLaw (ρ : ProbabilityMeasure Record) := ρ.map coupled_meas.aemeasurable

variable {β : ℕ → ℝ} (h : ∀ n, β n ∈ Ioo (0:ℝ) 2)
    (hl : Tendsto β atTop (𝓝 2)) {ρ : ProbabilityMeasure Record}
    (hc : Tendsto (fun n => radialRecord (h n)) atTop (𝓝 ρ))

include hl hc in
theorem planar_limit :
    Tendsto (fun n => planarLaw (radialRecord (h n))) atTop (𝓝 (planarLaw ρ)) := by
  letI := TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure Boundary)
  letI := record_polish
  obtain ⟨c,hc'⟩ := (cost_limit hl).bddAbove_range
  let C := max c (momentCost 2 2 (-1))
  have he (m : ℕ) (w : Record) :
      dist (coupled w) (approx m w) = dist (harmonic w) (trunc m w) := by
    simp only [coupled,approx,Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
  have hζ := Complex.isPrimitiveRoot_exp 3 (by decide)
  have hn := hζ.norm'_eq_one (by decide)
  apply transfer hc coupled_meas approx_cont
  intro ε hε
  refine ⟨bound C ε,bound_limit C hε,?_,?_⟩
  · intro m n
    simp_rw [he]
    have hp := radial_charge_pos (h n)
    have hs : 0 ≤ speed (boundaryCharge (β n)) (β n) :=
      div_nonneg (mul_nonneg (h n).1.le hp.le) (by norm_num)
    exact probability_bound (radial_formula (h n) hζ) hn hp hs
      ((hc' (mem_range_self n)).trans (le_max_left _ _)) hε m
  · intro m
    simp_rw [he]
    exact probability_bound (cluster_formula h hl hc hζ) hn (by norm_num) (by norm_num)
      (le_max_right _ _) hε m

end NearCritical

end DiskDet.Sobolev.Change

