import DiskDet.StripFinite

/-! Passing from a coupling to weak convergence and to real moments. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Strip
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

open Sobolev ModeChange MobiusChart CriticalLocalization PerimeterDraw NearCritical
open UniformEmbedding SequenceLaw TwoCharge CriticalLength
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open scoped BoundedContinuousFunction
namespace Radius
variable {W : Type*} [MeasurableSpace W]

variable {X Y : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y]

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem pair_limit (P : Measure W) {F : ℕ → W → X} {G : ℕ → W → Y}
    {f : W → X} {g : W → Y} (hf : InProbability P F f) (hg : InProbability P G g) :
    InProbability P (fun n x => (F n x,G n x)) (fun x => (f x,g x)) := by
  intro u hu
  obtain ⟨v,hv,h₁⟩ := hf u hu
  obtain ⟨w,hw,h₂⟩ := hg (u ∘ v) (hu.comp hv)
  refine ⟨v ∘ w,hv.comp hw,?_⟩
  filter_upwards [h₁,h₂] with x hx hy
  exact (hx.comp hw.tendsto_atTop).prodMk_nhds hy

theorem weak_limit (P : ProbabilityMeasure W) {F : ℕ → W → X} {f : W → X}
    (hF : ∀ n, Measurable (F n)) (hf : Measurable f) (hl : InProbability P.toMeasure F f) :
    Tendsto (fun n => P.map (hF n).aemeasurable) atTop (𝓝 (P.map hf.aemeasurable)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  simp only [ProbabilityMeasure.toMeasure_map,integral_map (hF _).aemeasurable
    g.continuous.measurable.aestronglyMeasurable,integral_map hf.aemeasurable
      g.continuous.measurable.aestronglyMeasurable]
  intro s hs
  by_contra h
  have hbad' : ∃ᶠ n in atTop, (∫ w, g (F n w) ∂P.toMeasure) ∉ s :=
    not_eventually.mp h
  obtain ⟨u,hu,hbad⟩ := extraction_of_frequently_atTop hbad'
  obtain ⟨v,hv,hv'⟩ := hl u hu
  have hvv : Tendsto (fun n => ∫ w, g (F (u (v n)) w) ∂P.toMeasure) atTop
      (𝓝 (∫ w, g (f w) ∂P.toMeasure)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
    · exact fun n => (g.continuous.measurable.comp (hF _)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => ae_of_all _ (fun w => g.norm_coe_le_norm _)
    · exact hv'.mono fun w hw => (g.continuous.tendsto _).comp hw
  obtain ⟨n,hn⟩ := (hvv.eventually hs).exists
  exact hbad (v n) hn

theorem real_moment {P : Measure W} {F : W → ℝ} {C : ℝ≥0∞}
    (hf : Measurable F) (hc : C ≠ ∞) (hp : ∀ᵐ w ∂P, 0 ≤ F w)
    (h : (∫⁻ w, ENNReal.ofReal (F w) ∂P) ≤ C) :
    Integrable F P ∧ (∫ w, F w ∂P) ≤ C.toReal := by
  have hi : Integrable F P :=
    ⟨hf.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hp).mpr
      (h.trans_lt (lt_top_iff_ne_top.mpr hc))⟩
  refine ⟨hi,?_⟩
  have hg := ENNReal.toReal_mono hc h
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp, ENNReal.toReal_ofReal
    (integral_nonneg_of_ae hp)] at hg
  exact hg

end Radius
end DiskDet.TripleAction.Strip
