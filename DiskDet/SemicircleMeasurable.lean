import DiskDet.SemicircleExtract

/-! # Measurable weak limit along a single deterministic subsequence -/
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.Chart UniformEmbedding Barrier
local notation "Ω" => FreeSample
local notation "M₀" => FiniteMeasure Boundary
local instance : Nonempty Boundary := ⟨pole⟩
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

theorem measure_meas_free {C : Ω → FiniteMeasure Boundary}
    (h : ∀ f : BTest, Measurable (fun x => ∫⁻ z, (f z : ℝ≥0∞) ∂(C x : Measure Boundary))) :
    Measurable (fun x => (C x : Measure Boundary)) := by
  have closed (F : Set Boundary) (hF : IsClosed F) :
      Measurable (fun x => (C x : Measure Boundary) F) := by
    have ht : Tendsto delta atTop (𝓝 0) := by
      have hn : Tendsto (fun n => -scale n) atTop atBot := by
        refine Filter.tendsto_atBot.mpr fun b => ?_
        filter_upwards [Filter.tendsto_atTop.mp scale_top (-b)] with n hn
        linarith
      exact Real.tendsto_exp_atBot.comp hn
    apply measurable_of_tendsto_metrizable' atTop (fun n =>
      h (thickenedIndicator (delta_pos n) F))
    apply tendsto_pi_nhds.mpr
    intro x
    exact tendsto_lintegral_thickenedIndicator_of_isClosed (C x : Measure Boundary) hF delta_pos ht
  have hu := closed _ isClosed_univ
  refine Measurable.measure_of_isPiSystem (BorelSpace.measurable_eq (α := Boundary))
    isPiSystem_isOpen ?_ hu
  intro s hs
  have hc := closed _ (show IsOpen s from hs).isClosed_compl
  have he (x) : (C x : Measure Boundary) s =
      (C x : Measure Boundary) univ - (C x : Measure Boundary) sᶜ := by
    rw [← measure_compl (show IsOpen s from hs).isClosed_compl.measurableSet
      (measure_ne_top _ _),compl_compl]
  simp_rw [he]
  exact hu.sub hc

theorem measurable_wick_subsequence (basis : SmoothBasis) {a : ℝ} (ha : 0 < a) (ha' : a < 2) :
    ∃ (s : ℕ → ℕ) (C : Ω → FiniteMeasure Boundary),
      StrictMono s ∧ Measurable (fun x => (C x : Measure Boundary)) ∧
      ∀ᵐ x ∂freeSource, Tendsto (fun n => wickCircle basis a (delta (s n)) x) atTop (𝓝 (C x)) := by
  classical
  obtain ⟨s,hs,h⟩ := extract_wick basis ha ha'
  let bad := {x | ¬∃ μ : FiniteMeasure Boundary,
      Tendsto (fun n => wickCircle basis a (delta (s n)) x) atTop (𝓝 μ)}
  let B := toMeasurable freeSource bad
  have hb : MeasurableSet B := measurableSet_toMeasurable _ _
  have hz : ∀ᵐ x ∂freeSource, x ∉ B := measure_eq_zero_iff_ae_notMem.mp
    ((measure_toMeasurable (μ := freeSource) bad).trans (ae_iff.mp h))
  let ν := fun n x => if x ∈ B then (0 : FiniteMeasure Boundary) else wickCircle basis a (delta (s n)) x
  have hv (x) : ∃ μ, Tendsto (fun n => ν n x) atTop (𝓝 μ) := by
    by_cases hx : x ∈ B
    · exact ⟨0,by simpa only [ν,if_pos hx] using
        (tendsto_const_nhds (x := (0 : FiniteMeasure Boundary)) (f := atTop (α := ℕ)))⟩
    · have hg : x ∉ bad := fun he => hx (subset_toMeasurable _ _ he)
      simp only [ν,if_neg hx]
      exact not_not.mp hg
  choose C hC using hv
  refine ⟨s,C,hs,measure_meas_free ?_,?_⟩
  · intro f
    have hm (n) : Measurable (fun x => (ν n x : Measure Boundary)) := by
      simp only [ν,apply_ite (fun u : FiniteMeasure Boundary => (u : Measure Boundary))]
      exact Measurable.ite hb measurable_const
        (wickCircle_meas basis (delta_pos (s n)) a)
    have hf := Measure.measurable_lintegral f.continuous.measurable.coe_nnreal_ennreal
    apply measurable_of_tendsto_metrizable' atTop (fun n => hf.comp (hm n))
    exact tendsto_pi_nhds.mpr fun x => FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp (hC x) f
  · filter_upwards [hz] with x hx
    simpa only [ν,if_neg hx] using hC x

end DiskDet.Semicircle
end
