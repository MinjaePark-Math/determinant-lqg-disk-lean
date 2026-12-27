import DiskDet.TraceMeasurability
import DiskDet.MellinAverage
import DiskDet.ZetaContinuation

/-! # Analytic remainder for the path integral of weighted heat traces -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral


variable {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (P : Coeff)

def weightedRemainder (t : ℝ) := averagedHeat hf t - P.model t

/-- A concrete estimate on the averaged trace, separate from any assumption
about a regularized determinant or an analytic continuation. -/
def WeightedExpansion : Prop :=
  weightedRemainder hf P =O[𝓝[>] 0] (fun t : ℝ => t ^ (1/2 : ℝ))

theorem local_weighted : LocallyIntegrableOn (weightedRemainder hf P) (Ioi 0) :=
  ((averaged_continuous (trace_measurable hf)).locallyIntegrableOn measurableSet_Ioi).sub
    P.local_model

theorem decay_weighted : ∃ d : ℝ, 0 < d ∧
    weightedRemainder hf P =O[atTop] (fun t => Real.exp (-d*t)) := by
  obtain ⟨d,hd,he⟩ := averaged_decay hf
  refine ⟨d,hd,he.congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have hn : t ∉ Ioc (0 : ℝ) 1 := fun h => ht.not_ge h.2
  simp [weightedRemainder,Coeff.model,powerCut,hn]

variable {hf P}

theorem weighted_analytic (h : WeightedExpansion hf P) :
    AnalyticOnNhd ℂ (mellin (weightedRemainder hf P)) strip := by
  obtain ⟨d,hd,he⟩ := decay_weighted hf P
  apply DifferentiableOn.analyticOnNhd _ strip_open
  intro s hs
  exact (mellin_differentiableAt_of_isBigO_rpow_exp (b := -(1/2)) hd
    (local_weighted hf P) he (by rw [neg_neg]; exact h) hs).differentiableWithinAt

def J (hf : ContDiff ℝ ∞ f) (p : ℝ) : ℂ :=
  ↑(∫ a in (0:ℝ)..1, insertion hf p a)

theorem weighted_split (h : WeightedExpansion hf P) {p : ℝ} (hp : 2 < p) :
    Complex.Gamma p * J hf p =
      mellin (weightedRemainder hf P) p + (P.area / ((p:ℂ)-1) + P.rim / ((p:ℂ)-1/2) +
        P.value / (p:ℂ)) := by
  obtain ⟨d,hd,he⟩ := decay_weighted hf P
  have hs : 1 < (p : ℂ).re := by rw [Complex.ofReal_re]; linarith
  have hr : MellinConvergent (weightedRemainder hf P) (p:ℂ) :=
    mellinConvergent_of_isBigO_rpow_exp (b := -(1/2)) hd (local_weighted hf P) he
      (by rw [neg_neg]; exact h) (by linarith)
  obtain ⟨hi,hi'⟩ := P.model_mellin hs
  have e : (fun t => weightedRemainder hf P t + P.model t) = averagedHeat hf := by
    funext t
    simp [weightedRemainder]
  rw [J,← averaged_mellin (trace_measurable hf) hp,← hi',← (hasMellin_add hr hi).2,e]

end DiskDet.Sobolev.Spectral

