import DiskDet.StripTiltWindow

/-! The lateral integral law is unchanged by any admissible radial tilt. -/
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
variable {A : SmoothBasis} {a b r s : ℝ}
local notation "B" => BoundaryPoint
local notation "Ω" => FreeSample

namespace Direction
variable (L : Direction A)

theorem adjusted_bounds (a u : ℝ) (hr : 0 < r) (D : Set ℝ) (ω : Ω) :
    let d := |-(a/2) * u| * L.C * r
    ENNReal.ofReal (exp (-d)) * windowMass A a r D ω ≤ L.adjustedMass a r u D ω ∧
      L.adjustedMass a r u D ω ≤ ENNReal.ofReal (exp d) * windowMass A a r D ω := by
  intro d
  have h {x : ℝ} (hx : x ≠ 0) : |-(a/2) * u * L.response r x| ≤ d := by
    rw [L.response_eq hx hr,abs_mul]
    unfold d
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (L.bound hx hr) (abs_nonneg _)
  unfold adjustedMass windowMass Sampling.total
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  constructor <;> apply lintegral_mono_ae <;> filter_upwards [line_regular] with x hx
  · exact mul_le_mul' (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (abs_le.mp (h hx.1)).1)) le_rfl
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (abs_le.mp (h hx.1)).2)) le_rfl

theorem unchanged (a u : ℝ) {D : Set ℝ} (hd : MeasurableSet D) {v : ℕ → ℝ}
    (hv : ∀ n, 0 < v n) (ht : Tendsto v atTop (𝓝 0)) {F : Ω → ℝ≥0∞} (hf : Measurable F)
    (hF : InProbability freeSource (fun n => windowMass A a (v n) D) F) :
    (L.law u).map F = freeSource.map F := by
  refine Sampling.compare_limits (fun i => L.adjusted_meas a u (hv i) hd)
    (fun i => window_meas A a (hv i) hd) hf hf ?_ hF (fun i => L.adjusted_law a u (hv i) hd)
  intro w hw
  obtain ⟨s,hs,h⟩ := hF w hw
  refine ⟨s,hs,?_⟩
  filter_upwards [(L.ac u).ae_le h] with ω hω
  have hd' := (ht.comp (hw.comp hs).tendsto_atTop).const_mul (|-(a/2) * u| * L.C)
  rw [mul_zero] at hd'
  have hn := hd'.neg
  rw [neg_zero] at hn
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (damped_limit hω hn) (damped_limit hω hd')
    (fun n => (L.adjusted_bounds a u (hv _) D ω).1)
    (fun n => (L.adjusted_bounds a u (hv _) D ω).2)

theorem unchanged_half (ha : a ∈ Ioo (0:ℝ) 2) (k : ℕ) {E : Set B}
    (he : E = right ∨ E = rightᶜ) (u : ℝ) :
    let F := fun x => ((projection A).lateral a (low ha)).part k x E
    (L.law u).map F = freeSource.map F := by
  have hm : MeasurableSet E := he.elim (fun h => h.symm ▸ right_meas)
    (fun h => h.symm ▸ right_meas.compl)
  let v := fun i : ℕ => (1:ℝ) / (i+1)
  have hp (i) : 0 < v i := by unfold v; positivity
  have hl : Tendsto v atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto v atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hl,Eventually.of_forall hp⟩
  exact L.unchanged a u (region_meas k hm) hp hl
    ((((projection A).lateral a (low ha)).part k).measurable_coe hm) (window_limit A ha hp ht k he)

end Direction

end Fixed
end Radius
end DiskDet.TripleAction.Strip
