import DiskDet.StripPeakWindow

/-! Disintegrating horizontal translations using a unit interval of maximizing times. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace DiskDet.DiameterGreen.Grid
open Sobolev Semicircle TripleAction.Strip.Radius TripleAction.Strip.Radius.Fixed
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
variable (A : SmoothBasis)

open FullField TripleAction
local notation "Ω" => FreeSample

variable {a : ℝ}

theorem along_joint : Measurable (fun z : Motion × ℝ => along z.2 z.1) := by
  apply eval_embed.measurable_comp_iff.mp
  exact measurable_pi_lambda _ fun j =>
    (show Continuous (fun z : Motion × ℝ => z.1 ((j:ℝ) + z.2)) from
      continuous_fst.eval (continuous_const.add continuous_snd)).measurable

def integrated (F : Motion → ℝ≥0∞) (f : Motion) := ∫⁻ b : ℝ, F (along b f)

theorem integrated_meas {F : Motion → ℝ≥0∞} (hf : Measurable F) :
    Measurable (integrated F) := (hf.comp along_joint).lintegral_prod_right'

theorem integrated_along (F : Motion → ℝ≥0∞) (b : ℝ) (f : Motion) :
    integrated F (along b f) = integrated F f := by
  have he (t : ℝ) : along t (along b f) = along (t+b) f := by
    apply ContinuousMap.ext
    intro s
    exact congrArg f (add_assoc s t b)
  unfold integrated
  simp_rw [he]
  exact lintegral_add_right_eq_self (fun t => F (along t f)) b

theorem slice_eq {F : Motion → ℝ≥0∞} (hf : Measurable F) (b d : ℝ) :
    (∫⁻ f, window.indicator (fun g => F (along b g)) f ∂radialMeasure A d) =
      ∫⁻ f, window.indicator (fun _ => F f) (along (-b) f) ∂radialMeasure A d := by
  have hm : Measurable (fun g => F (along b g)) := hf.comp (along_meas b)
  conv_lhs => rw [← radial_stationary A (-b) d]
  rw [lintegral_map (hm.indicator window_meas) (along_meas _)]
  apply lintegral_congr
  intro f
  have he : along b (along (-b) f) = f := by
    ext t
    simp [along]
  by_cases h : along (-b) f ∈ window <;> simp [h,he]

theorem horizontal (ha : a ∈ Ioo (0:ℝ) 2) {F : Motion → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ f, window.indicator (integrated F) f ∂radialMeasure A (drift a)) =
      ∫⁻ f, F f ∂radialMeasure A (drift a) := by
  letI : SFinite (radialMeasure A (drift a)) := by unfold radialMeasure; infer_instance
  let P := radialMeasure A (drift a)
  let G := fun (f : Motion) (b : ℝ) => window.indicator (fun g => F (along b g)) f
  let H := fun (b : ℝ) (f : Motion) => window.indicator (fun _ => F f) (along (-b) f)
  have hg : Measurable (Function.uncurry G) := by
    have he : Function.uncurry G = (Prod.fst ⁻¹' window).indicator
        (fun z : Motion × ℝ => F (along z.2 z.1)) := by
      funext z
      by_cases h : z.1 ∈ window <;> simp [Function.uncurry,G,h]
    rw [he]
    exact (hf.comp along_joint).indicator (measurable_fst window_meas)
  have hh : Measurable (Function.uncurry H) := by
    let J := fun z : ℝ × Motion => along (-z.1) z.2
    have hj : Measurable J := along_joint.comp (measurable_snd.prodMk measurable_fst.neg)
    have he : Function.uncurry H = (J ⁻¹' window).indicator (F ∘ Prod.snd) := by
      funext z
      by_cases h : along (-z.1) z.2 ∈ window <;> simp [Function.uncurry,H,J,h]
    rw [he]
    exact (hf.comp measurable_snd).indicator (hj window_meas)
  calc
    _ = ∫⁻ f, ∫⁻ b : ℝ, G f b ∂volume ∂P := by
      apply lintegral_congr
      intro f
      by_cases h : f ∈ window <;> simp [h,G,integrated]
    _ = ∫⁻ b : ℝ, ∫⁻ f, G f b ∂P ∂volume := lintegral_lintegral_swap hg.aemeasurable
    _ = ∫⁻ b : ℝ, ∫⁻ f, H b f ∂P ∂volume := lintegral_congr fun b => slice_eq A hf b _
    _ = ∫⁻ f, ∫⁻ b : ℝ, H b f ∂volume ∂P := lintegral_lintegral_swap hh.aemeasurable
    _ = _ := lintegral_congr_ae ((window_mass A ha).mono fun f h => h (F f))

end DiskDet.DiameterGreen.Grid
