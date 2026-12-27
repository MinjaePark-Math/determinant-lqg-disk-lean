import DiskDet.HeatDecay
import DiskDet.HeatSubtraction

/-! # The holomorphic Mellin remainder under an explicit small-time estimate -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral


variable {σ : ℂ → ℝ} {hσ : ContDiff ℝ ∞ σ} (S : System hσ) (P : Coeff)

def System.remainder (t : ℝ) := S.heatC t - P.model t

/-- This is a separate small-time estimate on the actual spectral trace.
The three coefficients are real, with the sign of the boundary term included. -/
def System.Expansion : Prop :=
  S.remainder P =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(-(1/2 : ℝ))))

theorem System.local_remainder : LocallyIntegrableOn (S.remainder P) (Ioi 0) :=
  (S.heat_continuous.locallyIntegrableOn measurableSet_Ioi).sub P.local_model

theorem System.decay_remainder : ∃ a : ℝ, 0 < a ∧
    S.remainder P =O[atTop] (fun t => Real.exp (-a * t)) := by
  obtain ⟨a,ha,he⟩ := S.heat_decay
  refine ⟨a,ha,he.congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have hn : t ∉ Ioc (0 : ℝ) 1 := fun h => ht.not_ge h.2
  simp [System.remainder,Coeff.model,powerCut,hn]

def strip : Set ℂ := {s | -(1/2) < s.re}

theorem strip_open : IsOpen strip := isOpen_lt continuous_const Complex.continuous_re

variable {S P}

theorem System.remainder_analytic (h : S.Expansion P) :
    AnalyticOnNhd ℂ (mellin (S.remainder P)) strip := by
  obtain ⟨a,ha,hd⟩ := S.decay_remainder P
  apply DifferentiableOn.analyticOnNhd _ strip_open
  intro s hs
  exact (mellin_differentiableAt_of_isBigO_rpow_exp ha (S.local_remainder P) hd h hs).differentiableWithinAt

theorem System.split_mellin (h : S.Expansion P) {s : ℂ} (hs : 1 < s.re) :
    Complex.Gamma s * S.zeta s =
      mellin (S.remainder P) s + (P.area / (s-1) + P.rim / (s-1/2) + P.value / s) := by
  obtain ⟨a,ha,hd⟩ := S.decay_remainder P
  have hr : MellinConvergent (S.remainder P) s :=
    mellinConvergent_of_isBigO_rpow_exp ha (S.local_remainder P) hd h
      (show -(1/2 : ℝ) < s.re by linarith)
  obtain ⟨hi,he⟩ := P.model_mellin hs
  have e : (fun t => S.remainder P t + P.model t) = S.heatC := by
    funext t
    simp [System.remainder]
  rw [← S.mellin_heat hs,← he,← (hasMellin_add hr hi).2,e]

end DiskDet.Sobolev.Spectral

