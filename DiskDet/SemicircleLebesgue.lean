import DiskDet.SemicircleCharge

/-! # Finite semicircle length measures with Lebesgue reference measure -/
open MeasureTheory Real Filter Topology Set
open scoped ENNReal
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.Chart UniformEmbedding
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => FreeSample
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

open scoped NNReal
local notation "M" => FiniteMeasure Boundary
variable (B : SmoothBasis) {a r : ℝ}

def halfLength (B : SmoothBasis) (a r : ℝ) (ω : Ω) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (lengthDensity B a r (x,ω)))

theorem halfLength_meas (hr : 0 < r) (a : ℝ) : Measurable (halfLength B a r) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [halfLength,withDensity_apply _ hs]
  exact (lengthDensity_meas B hr a).ennreal_ofReal.lintegral_prod_left

def stretch (a t : ℝ) : ℝ≥0 := ⟨lengthFactor a * exp t,
  (mul_pos (lengthFactor_pos a) (exp_pos t)).le⟩

theorem stretch_pos (a t : ℝ) : 0 < stretch a t :=
  mul_pos (lengthFactor_pos a) (exp_pos t)

theorem stretch_cont (a : ℝ) : Continuous (stretch a) := by
  unfold stretch
  fun_prop

theorem lineRaw_scaled (hr : 0 < r) (a t : ℝ) (ω : Ω) :
    stretch a t • lineRaw B a r ω =
      volume.withDensity (fun x => ENNReal.ofReal ((lengthFactor a * exp t) *
        (jac x * fullDensity B a r (x,ω)))) := by
  have hm : Measurable (fun x => fullDensity B a r (x,ω)) :=
    (fullDensity_meas B hr a).comp (measurable_id.prodMk measurable_const)
  change (↑(stretch a t) : ℝ≥0∞) • (lineRaw B a r ω) = _
  rw [lineRaw,lineLaw,← withDensity_mul _ jac_cont.measurable.ennreal_ofReal hm.ennreal_ofReal,
    ← withDensity_smul _ (f := (fun x => ENNReal.ofReal (jac x)) *
      (fun x => ENNReal.ofReal (fullDensity B a r (x,ω)))) (jac_cont.measurable.ennreal_ofReal.mul hm.ennreal_ofReal)]
  congr 1
  funext x
  rw [ENNReal.ofReal_mul (mul_pos (lengthFactor_pos a) (exp_pos _)).le,
    ENNReal.ofReal_mul (jac_pos x).le]
  simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
  rw [show lengthFactor a * exp t = ((stretch a t : ℝ≥0) : ℝ) from rfl,
    ENNReal.ofReal_coe_nnreal]

theorem halfLength_bounds (ha : 0 < a) (hr : 0 < r) (ω : Ω) :
    stretch a (-2*r) • lineRaw B a r ω ≤ halfLength B a r ω ∧
    halfLength B a r ω ≤ stretch a (2*r) • lineRaw B a r ω := by
  rw [lineRaw_scaled B hr,lineRaw_scaled B hr]
  exact ⟨withDensity_mono (ae_of_all _ fun x =>
      ENNReal.ofReal_le_ofReal (length_bounds B x ha hr ω).1),
    withDensity_mono (ae_of_all _ fun x =>
      ENNReal.ofReal_le_ofReal (length_bounds B x ha hr ω).2)⟩

theorem halfLength_finite (ha : 0 < a) (hr : 0 < r) :
    ∀ᵐ ω ∂freeSource, IsFiniteMeasure (halfLength B a r ω) := by
  filter_upwards [lineRaw_finite B hr a] with ω h
  exact isFiniteMeasure_of_le _ (halfLength_bounds B ha hr ω).2

def arcLength (B : SmoothBasis) (a r : ℝ) (ω : Ω) : M := by
  classical
  exact if h : IsFiniteMeasure (halfLength B a r ω) then
    ⟨(halfLength B a r ω).map edge,by infer_instance⟩ else 0

theorem arcLength_ae (ha : 0 < a) (hr : 0 < r) :
    ∀ᵐ ω ∂freeSource, (arcLength B a r ω : Measure Boundary) = (halfLength B a r ω).map edge := by
  filter_upwards [halfLength_finite B ha hr] with ω h
  rw [arcLength,dif_pos h]
  rfl

theorem arcLength_meas (hr : 0 < r) (a : ℝ) :
    Measurable (fun ω => (arcLength B a r ω : Measure Boundary)) := by
  classical
  have hm := halfLength_meas B hr a
  have hs : MeasurableSet {ω | IsFiniteMeasure (halfLength B a r ω)} := by
    have he : {ω | IsFiniteMeasure (halfLength B a r ω)} = {ω | halfLength B a r ω univ < ⊤} :=
      Set.ext fun _ => ⟨fun h => h.measure_univ_lt_top,fun h => ⟨h⟩⟩
    rw [he]
    exact measurableSet_lt ((Measure.measurable_coe MeasurableSet.univ).comp hm) measurable_const
  have he : (fun ω => (arcLength B a r ω : Measure Boundary)) =
      (fun ω => if IsFiniteMeasure (halfLength B a r ω) then
        (halfLength B a r ω).map edge else 0) := by
    funext ω
    by_cases h : IsFiniteMeasure (halfLength B a r ω)
    · rw [if_pos h,arcLength,dif_pos h]
      rfl
    · rw [if_neg h,arcLength,dif_neg h]
      rfl
  rw [he]
  exact ((Measure.measurable_map edge edge_cont.measurable).comp hm).ite hs measurable_const

theorem arcLength_bounds (ha : 0 < a) (hr : 0 < r) :
    ∀ᵐ ω ∂freeSource,
      (↑(stretch a (-2*r) • wickCircle B a r ω) : Measure Boundary) ≤
        (arcLength B a r ω : Measure Boundary) ∧
      (arcLength B a r ω : Measure Boundary) ≤
        (↑(stretch a (2*r) • wickCircle B a r ω) : Measure Boundary) := by
  filter_upwards [arcLength_ae B ha hr,wickCircle_ae B hr a] with ω h k
  change stretch a (-2*r) • (wickCircle B a r ω : Measure Boundary) ≤ _ ∧
    _ ≤ stretch a (2*r) • (wickCircle B a r ω : Measure Boundary)
  rw [h,k,← Measure.map_smul,← Measure.map_smul]
  exact ⟨Measure.map_mono (halfLength_bounds B ha hr ω).1 edge_cont.measurable,
    Measure.map_mono (halfLength_bounds B ha hr ω).2 edge_cont.measurable⟩

end DiskDet.Semicircle
end
