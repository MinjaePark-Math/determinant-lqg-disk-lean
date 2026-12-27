import DiskDet.StripMovingOrbit

/-! Finite positive mass of the two-pole circle chaos for every subcritical charge. -/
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

open FullField

namespace Reconstruct

namespace Moving

open HarmonicMass
local notation "Pstd" => Loops.coordinateLaw 1
variable (c : Sobolev.Chart)

open Metric
local notation "U" => UniformEmbedding.Boundary
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
variable (ha : a ∈ Ioo (0:ℝ) 2)

open RadialPairMoment
local instance : CompactSpace U := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1

def left : U := ⟨-1,by simp⟩
def right : U := ⟨1,by simp⟩

def double (a : ℝ) (w z v : U) := Palm.pair a w v * Palm.pair a z v

theorem double_meas (a : ℝ) (w z : U) : Measurable (double a w z) :=
  (Palm.pair_meas _ _).mul (Palm.pair_meas _ _)

theorem double_int {μ : Measure U} [IsFiniteMeasure μ] {w z : U} (hwz : w ≠ z)
    (hw : Integrable (Palm.pair a w) μ) (hz : Integrable (Palm.pair a z) μ) :
    Integrable (double a w z) μ := by
  have hi : LocallyIntegrable (double a w z) μ := by
    intro v
    by_cases hv : v = z
    · subst v
      rw [show double a w z = fun v => Palm.pair a z v * Palm.pair a w v from
        funext fun _ => mul_comm _ _]
      exact Palm.local_mul hz (Palm.pair_meas a w) (Palm.pair_cont a hwz.symm)
    exact Palm.local_mul hw (Palm.pair_meas a z) (Palm.pair_cont a hv)
  simpa using hi.integrableOn_isCompact isCompact_univ

def inserted (a : ℝ) (w z : U) (μ : Measure U) :=
  μ.withDensity (fun v => ENNReal.ofReal (double a w z v))

theorem double_mass {w z : U} (hwz : w ≠ z) :
    ∀ᵐ ω ∂Pstd, let μ := inserted a w z (sub_limit ha.1 ha.2 ω).toMeasure
      0 < μ univ ∧ μ univ < ∞ := by
  filter_upwards [single_mark_finite ha.1 ha.2 w,single_mark_finite ha.1 ha.2 z,
    sub_positive_open ha.1 ha.2 isOpen_univ (show (univ : Set U).Nonempty from
      ⟨right,mem_univ _⟩)] with ω hw hz hp
  have hf : IsFiniteMeasure (inserted a w z (sub_limit ha.1 ha.2 ω).toMeasure) :=
    isFiniteMeasure_withDensity_ofReal (double_int (a := a) hwz hw hz).hasFiniteIntegral
  have hac : (sub_limit ha.1 ha.2 ω).toMeasure ≪
      inserted a w z (sub_limit ha.1 ha.2 ω).toMeasure :=
    withDensity_absolutelyContinuous' (double_meas a w z).ennreal_ofReal.aemeasurable
      (ae_of_all _ fun v => (ENNReal.ofReal_pos.mpr (by unfold double Palm.pair RadialPairMoment.kernel; positivity)).ne')
  exact ⟨pos_iff_ne_zero.mpr fun h => hp.ne' (hac h),hf.measure_univ_lt_top⟩

def offset (a : ℝ) := ENNReal.ofReal (exp (a^2/2 * log 2))

theorem density_poles (a : ℝ) (u : U) :
    poleDensity a (rim.symm u) = offset a * ENNReal.ofReal (double a left right u) := by
  change ENNReal.ofReal (exp (a/2*(a*Radius.jac u.val))) = _
  have he : ‖u.val - 1‖ = ‖1 - u.val‖ := norm_sub_rev _ _
  simp only [offset,double,left,right,Palm.pair,RadialPairMoment.kernel,Complex.ofReal_one,one_mul,
    sub_neg_eq_add,he,add_comm u.val (1:ℂ)]
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,← exp_add,Radius.jac]
  congr 2
  ring

theorem positive_product {x y : ℝ≥0∞} (hx : 0 < x) (hy : 0 < y) : 0 < x*y :=
  pos_iff_ne_zero.mpr (mul_ne_zero hx.ne' hy.ne')

def poleConstant (a c : ℝ) :=
  poleScale a c * ((Semicircle.stretch a 0 : ℝ≥0∞) * offset a)

theorem poleConstant_good (c : ℝ) (ha' : a < 2) :
    0 < poleConstant a c ∧ poleConstant a c < ∞ := by
  have hk := ENNReal.coe_pos.mpr (criticalScale_pos ha')
  have hs := ENNReal.coe_pos.mpr (stretch_pos a 0)
  unfold poleConstant poleScale offset
  exact ⟨positive_product (positive_product hk (ENNReal.ofReal_pos.mpr (exp_pos _)))
    (positive_product hs (ENNReal.ofReal_pos.mpr (exp_pos _))),
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
      (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)⟩

theorem pole_measure : ∀ᵐ ω ∂freeSource, ∀ c : ℝ,
    twoLength ha (ω,c) = poleConstant a c •
      (inserted a left right (sub_limit ha.1 ha.2 ω.2).toMeasure).map rim.symm := by
  filter_upwards [second.quasiMeasurePreserving.ae (circle_eq_sub_limit ha)] with ω h c
  have he : radialCircle ha ω = sub_limit ha.1 ha.2 ω.2 := h
  have hd : poleDensity a ∘ rim.symm =
      offset a • (fun v => ENNReal.ofReal (double a left right v)) :=
    funext (density_poles a)
  have hb : circleBase ha ω = (Semicircle.stretch a 0 : ℝ≥0∞) •
      (sub_limit ha.1 ha.2 ω.2).toMeasure.map rim.symm := by
    rw [circleBase,lengthLimit,he,FiniteMeasure.toMeasure_smul,Measure.map_smul]
    rfl
  change poleScale a c • (circleBase ha ω).withDensity (poleDensity a) = _
  rw [hb,withDensity_smul_measure,map_density_comp _ rim.symm.continuous.measurable
    (poleDensity_meas _),hd,withDensity_smul' _ _ (show offset a ≠ ∞ from ENNReal.ofReal_ne_top),
    Measure.map_smul,poleConstant,mul_smul,mul_smul,inserted]

theorem pole_mass : ∀ᵐ ω ∂freeSource, ∀ c : ℝ,
    0 < twoLength ha (ω,c) univ ∧ twoLength ha (ω,c) univ < ∞ := by
  have hn : left ≠ right := fun h => by
    have : (-1:ℂ) = 1 := congrArg Subtype.val h
    norm_num at this
  filter_upwards [pole_measure ha,second.quasiMeasurePreserving.ae
    (double_mass ha hn)] with ω h e c
  rw [h,Measure.smul_apply,smul_eq_mul,Measure.map_apply rim.symm.continuous.measurable
    MeasurableSet.univ,preimage_univ]
  have hh := poleConstant_good c ha.2
  exact ⟨positive_product hh.1 e.1,ENNReal.mul_lt_top hh.2 e.2⟩

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
