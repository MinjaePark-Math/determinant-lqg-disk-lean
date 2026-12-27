import DiskDet.StripCutTime

/-! Future of the path seen from its maximum at every deterministic nonnegative time. -/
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

variable {G H : Motion → ℝ≥0∞}

theorem resample_at (ha : a ∈ Ioo (0:ℝ) 2) (ht : 0 ≤ t)
    (hm : Measurable H) (hc : Continuous (fun f => (H f).toReal)) (hh : ∀ f, H f ≤ 1)
    (hgm : Measurable G) (hgc : Continuous (fun f => (G f).toReal)) (hg : ∀ f, G f ≤ 1) :
    value A ha (fun s => pair s H G) 1 t = value A ha (fun s => H ∘ history s) G t := by
  let L := value A ha (fun s => pair s H G) 1
  let R := value A ha (fun s => H ∘ history s) G
  have hl : Continuous L := value_cont A ha (fun s => pair_cont s hc hgc)
    (pair_time hc hgc) (fun _ _ => mul_le_one' (hh _) (hg _)) (fun _ => le_rfl)
  have hr : Continuous R := value_cont A ha (U := fun s => H ∘ history s)
    (fun s => hc.comp (history_cont s)) (fun f => hc.comp (history_time f))
    (fun _ _ => hh _) hg
  have h : L |t| = R |t| := by
    refine Rat.denseRange_cast.induction_on (p := fun x : ℝ => L |x| = R |x|) t
      (isClosed_eq (hl.comp continuous_abs) (hr.comp continuous_abs)) ?_
    intro q
    rw [← Rat.cast_abs]
    exact rational_resample A ha (abs_nonneg q) hm hc hh hgm hgc hg
  rwa [abs_of_nonneg ht] at h

theorem future_law (ha : a ∈ Ioo (0:ℝ) 2) (ht : 0 ≤ t)
    (hm : Measurable H) (hc : Continuous (fun f => (H f).toReal)) (hh : ∀ f, H f ≤ 1)
    (hgm : Measurable G) (hgc : Continuous (fun f => (G f).toReal)) (hg : ∀ f, G f ≤ 1) :
    (∫ f, (H (history t f)).toReal * (G (restart t f)).toReal *
       kernel (drift a) (max (-f t) 0) ∂(rightLaw A ha).toMeasure) =
    ∫ f, (H (history t f)).toReal *
      (∫⁻ g in stay (-f t), G g ∂process A a).toReal ∂(rightLaw A ha).toMeasure := by
  have he (x : ℝ) : reward A a 1 x = kernel (drift a) (max x 0) := by
    rw [← remain_eq A ha]
    simp [reward,testMass,remain]
  simpa only [value,settled,pair,Function.comp_apply,ENNReal.toReal_mul,he] using
    resample_at A ha ht hm hc hh hgm hgc hg

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
