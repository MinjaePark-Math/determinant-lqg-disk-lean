import DiskDet.RetainedTurn
import DiskDet.RetainedDensity
import DiskDet.LimitDomination

/-! # Domination on observed fields and measures -/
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

variable {a b : Charges} {P Q : Measure State} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ζ : ℂ} {r t : ℝ} (d : Admissible P a ζ r) (e : Admissible Q b ζ t) {m n : ℕ}

open Forecast

variable (B : SmoothBasis)

theorem turn_map (hm : 0 < 2*m) (τ : ℝ) {μ : Measure Sample} (hac : μ ≪ sampleLaw a.q P) :
    (μ.map ((harmonicHead d m).T (vector m τ))).map (retain B) =
      (μ.map (retain B)).map (turn (rate a) τ) := by
  rw [Measure.map_map (retain_meas B) ((harmonicHead d m).mT _),
    Measure.map_map (turn_cont _ _).measurable (retain_meas B)]
  exact Measure.map_congr (hac.ae_le (turn_retain d B hm τ))

include d in
theorem target_ac (τ : ℝ) :
    ((sampleLaw a.q P).map (retain B)).map (turn (rate a) τ) ≪
      (sampleLaw a.q P).map (retain B) := by
  rw [← turn_map d B (by decide : 0 < 2*(1:ℕ)) τ (Measure.AbsolutelyContinuous.rfl),
    (harmonicHead d 1).translate]
  exact (withDensity_absolutelyContinuous _ _).map (retain_meas B)

theorem observe_dom (n : ℕ) (hm : 0 < 2*m) (τ : ℝ) :
    let μ := (ModeChange.tilted (diskData B d) (diskData B e) ζ (n,m)).map (retain B)
    ENNReal.ofReal (lower a b r t (vector 1 τ)) • μ ≤
      μ.map (turn (rate a) τ) + μ.map (turn (rate a) (-τ)) := by
  let ν := ModeChange.tilted (diskData B d) (diskData B e) ζ (n,m)
  have hac : ν ≪ sampleLaw a.q P := withDensity_absolutelyContinuous _ _
  dsimp only
  rw [← turn_map d B hm τ hac,← turn_map d B hm (-τ) hac,vector_neg,← same_lower a b r t hm τ]
  apply Measure.le_iff.mpr
  intro S hS
  have h := sample_dom d e B n (vector m τ)
  have hi := Measure.le_iff.mp h _ (retain_meas B hS)
  simp only [Measure.smul_apply,Measure.add_apply,Measure.map_apply (retain_meas B) hS]
  simpa only [Measure.smul_apply,Measure.add_apply] using hi

theorem joint_dom {i : ℕ → ℕ × ℕ} (hi : Tendsto i atTop atTop)
    {p : ℕ → ProbabilityMeasure Output} {μ : ProbabilityMeasure Output}
    (hp : ∀ k, (p k).toMeasure =
      (ModeChange.tilted (diskData B d) (diskData B e) ζ (i k)).map (retain B))
    (hl : Tendsto p atTop (𝓝 μ)) (τ : ℝ) :
    μ.toMeasure ≪ μ.toMeasure.map (turn (rate a) τ) + μ.toMeasure.map (turn (rate a) (-τ)) := by
  letI := TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure Boundary)
  apply limit_dom (turn_cont _ _) (turn_cont _ _)
    (c := ENNReal.ofReal (lower a b r t (vector 1 τ)))
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top hl
  filter_upwards [hi.eventually (eventually_ge_atTop ((0,1) : ℕ × ℕ))] with k hk
  rw [hp]
  have hk' : 1 ≤ (i k).2 := hk.2
  exact observe_dom d e B (i k).1 (m := (i k).2) (by omega) τ

end Retained

end DiskDet.Sobolev.Change

