import DiskDet.StripCrossingTail

/-! The survival probabilities converge uniformly in the initial distance from the barrier. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace DiskDet.DiameterGreen.Grid
open Sobolev Semicircle TripleAction.Strip.Radius TripleAction.Strip.Radius.Fixed
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
variable (A : SmoothBasis)


local notation "Ω" => FreeSample
variable {a r : ℝ}

namespace Contest
variable {H : ℝ → ℝ} {i j : ℤ} {n : ℕ} {T R : ℝ}


open Direction

namespace Crossing
variable {f : Motion} {d x t : ℝ} {k l : ℕ}

theorem chance_real_le (hd : 0 < d) (x : ℝ) (n : ℕ) :
    (chance A d x n).toReal ≤ exp (-d*x) := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (chance_le A hd x n)
  rwa [ENNReal.toReal_ofReal (exp_pos _).le] at h

theorem uniform_compact (hd : 0 < d) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) R,
      dist (exp (-d*x)) (chance A d x n).toReal < ε := by
  by_contra hh
  have hbad : ∃ᶠ n in atTop, ∃ x ∈ Icc (0:ℝ) R,
      ε ≤ dist (exp (-d*x)) (chance A d x n).toReal := by
    simp only [Filter.Frequently,not_exists,not_and,not_le]
    exact hh
  obtain ⟨φ,hφ,hb⟩ := extraction_of_frequently_atTop hbad
  choose u hu hv using hb
  obtain ⟨z,_,ψ,hψ,hz⟩ := isCompact_Icc.tendsto_subseq hu
  have h₁ := chance_along A (hφ.tendsto_atTop.comp hψ.tendsto_atTop) hd
    (fun i => (hu (ψ i)).1) hz
  have h₂ := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h₁
  rw [ENNReal.toReal_ofReal (exp_pos _).le] at h₂
  have h₃ := Real.continuous_exp.continuousAt.tendsto.comp (hz.const_mul (-d))
  have h₄ := h₃.dist h₂
  rw [dist_self] at h₄
  exact hε.not_ge (ge_of_tendsto' h₄ (fun i => hv (ψ i)))

theorem uniform_chance (hd : 0 < d) :
    TendstoUniformlyOn (fun n x => (chance A d x n).toReal) (fun x => exp (-d*x))
      atTop (Ici (0:ℝ)) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let R := -log ε / d
  filter_upwards [uniform_compact A hd R hε] with n hn x hx
  rcases le_or_gt x R with hl|hl
  · exact hn x ⟨hx,hl⟩
  have h : -d*x < log ε := by linarith [(div_lt_iff₀ hd).mp hl]
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (chance_real_le A hd x n))]
  exact lt_of_le_of_lt (sub_le_self _ ENNReal.toReal_nonneg) ((exp_lt_exp.mpr h).trans_eq
    (exp_log hε))

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
