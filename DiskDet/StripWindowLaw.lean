import DiskDet.StripRegular

/-! Exact invariance of the regularized lateral mass under joint scaling
of the observation radius and the interval on the boundary line. -/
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

def scaledRaw (a r b : ℝ) (D : Set ℝ) (p : Ω × ℝ) :=
  ENNReal.ofReal b * raw A a (b*r) D (p.1,b*p.2)

theorem scaled_measurability (a : ℝ) (hr : 0 < r) (hb : 0 < b)
    {D : Set ℝ} (hd : MeasurableSet D) :
    Measurable (scaledRaw A a r b D) :=
  measurable_const.mul ((raw_meas A a (mul_pos hb hr) hd).comp
    (measurable_fst.prodMk (measurable_const.mul measurable_snd)))

theorem scaled_same (a : ℝ) (hr : 0 < r) (hb : 0 < b) (D : Set ℝ) :
    Same freeSource (scaledRaw A a r b D)
      (raw A a r ((fun t => b*t) ⁻¹' D)) {t | t ≠ 0} := by
  intro n t ht
  let H := fun y : Fin n → ℝ => fun i =>
    D.indicator (fun _ => profile a r (t i) (y i)) (b*t i)
  have hm : Measurable H := by
    apply measurable_pi_lambda
    intro i
    by_cases h : b*t i ∈ D
    · simp only [H,indicator_of_mem h,profile]
      fun_prop
    simp only [H,indicator_of_notMem h]
    exact measurable_const
  let G := fun (l : ℝ) (x : Ω) (i : Fin n) => difference A (l*t i) (l*r) x
  have hh (l) : Measurable (G l) := measurable_pi_lambda _ (fun i => diff_meas A _ _)
  have hl : freeSource.map (G b) = freeSource.map (G 1) := by
    simpa only [G,one_mul] using joint_dilation A hb t (fun _ => r) ht (fun _ => hr)
  have eqb : freeSource.map (fun ω i => scaledRaw A a r b D (ω,t i)) =
      (freeSource.map (G b)).map H := by
    rw [Measure.map_map hm (hh b)]
    apply Measure.map_congr
    filter_upwards [ae_all_iff.mpr (fun i => fieldDiff_ae A (mul_pos hb hr)
      (mul_ne_zero hb.ne' (show t i ≠ 0 from ht i)))] with x hx
    funext i
    by_cases h : b*t i ∈ D
    · simp only [scaledRaw,raw,H,Function.comp_apply,indicator_of_mem h,G]
      rw [show fieldDiff A (b*r) (x,b*t i) = _ from hx i]
      exact profile_scale a hr hb (ht i) _
    simp [scaledRaw,raw,H,h]
  rw [eqb,hl,Measure.map_map hm (hh 1)]
  apply Measure.map_congr
  filter_upwards [ae_all_iff.mpr (fun i => fieldDiff_ae A hr (show t i ≠ 0 from ht i))] with x hx
  funext i
  by_cases h : b*t i ∈ D
  · simp [H,G,raw,h,show fieldDiff A r (x,t i) = _ from hx i]
  simp [H,G,raw,h]

theorem window_law (a : ℝ) (hr : 0 < r) (hb : 0 < b) {D : Set ℝ} (hd : MeasurableSet D) :
    freeSource.map (windowMass A a (b*r) D) =
      freeSource.map (windowMass A a r ((fun t => b*t) ⁻¹' D)) := by
  have he : windowMass A a (b*r) D = Sampling.total volume (scaledRaw A a r b D) := by
    funext x
    exact (Sampling.dilation hb (show Measurable (fun t => raw A a (b*r) D (x,t)) from
      (raw_meas A a (mul_pos hb hr) hd).comp measurable_prodMk_left)).symm
  rw [he]
  exact line_law (scaled_measurability A a hr hb hd)
    (raw_meas A a hr (hd.preimage (measurable_const.mul measurable_id)))
    (scaled_same A a hr hb D)

end Fixed
end Radius
end DiskDet.TripleAction.Strip
