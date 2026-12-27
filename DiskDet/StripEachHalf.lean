import DiskDet.StripWindowLimit

/-! Stationarity of each half of a strip band for the actual projected free field. -/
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

namespace Fixed
open Semicircle Real DiameterGreen DiameterGreen.Grid DiameterGreen.Sampling
variable (A : SmoothBasis) {a b r s : ℝ}
local notation "B" => BoundaryPoint
local notation "Ω" => FreeSample

theorem translated_window (a : ℝ) (k : ℕ) {E : Set B} (he : E = right ∨ E = rightᶜ) :
    ∃ b : ℝ, 0 < b ∧ ∀ r : ℝ, 0 < r →
      freeSource.map (windowMass A a (b*r) (region k E)) =
        freeSource.map (windowMass A a r (region 0 E)) := by
  obtain ⟨d,hd⟩ := shift_region k he
  have hm : MeasurableSet E := he.elim (fun h => h.symm ▸ right_meas)
    (fun h => h.symm ▸ right_meas.compl)
  refine ⟨exp d,exp_pos _,fun r hr => ?_⟩
  rw [window_law A a hr (exp_pos d) (region_meas k hm)]
  apply Measure.map_congr
  apply Eventually.of_forall
  intro ω
  apply lintegral_congr_ae
  filter_upwards [hd] with x hx
  by_cases h : x ∈ region 0 E
  · simp [raw,h,hx.mpr h]
  simp [raw,h,mt hx.mp h]

theorem each_half (ha : a ∈ Ioo (0:ℝ) 2) :
    EachHalf ((projection A).lateral a (low ha)) := by
  intro k E he
  obtain ⟨b,hb,hh⟩ := translated_window A a k he
  have hm : MeasurableSet E := he.elim (fun h => h.symm ▸ right_meas)
    (fun h => h.symm ▸ right_meas.compl)
  let v := fun i : ℕ => (1:ℝ) / (i+1)
  have hp (i) : 0 < v i := by unfold v; positivity
  have hl : Tendsto v atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto v atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hl,Eventually.of_forall hp⟩
  have hp' (i) := mul_pos hb (hp i)
  have ht' : Tendsto (fun i => b*v i) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [mul_zero] using hl.const_mul b,
      Eventually.of_forall hp'⟩
  let l := (projection A).lateral a (low ha)
  exact Sampling.mass_law (fun n => window_meas A a (hp' n) (region_meas k hm))
    (fun n => window_meas A a (hp n) (region_meas 0 hm))
    ((l.part k).measurable_coe hm) ((l.part 0).measurable_coe hm)
    (window_limit A ha hp' ht' k he) (window_limit A ha hp ht 0 he) (fun n => hh _ (hp n))

end Fixed
end Radius
end DiskDet.TripleAction.Strip
