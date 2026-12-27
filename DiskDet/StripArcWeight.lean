import DiskDet.StripPinError

/-! The finite-radius boundary weights under the Gaussian translation. -/
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped InnerProductSpace NNReal ENNReal
noncomputable section
namespace DiskDet.DiameterGreen
open Semicircle HarmonicMass Sobolev
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "H" => Lp ℝ 2 Pstd
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
variable (A : SmoothBasis) {r : ℝ}

open TripleAction.Palm.MarkLimit
variable (q : ℝ)

open Real UniformEmbedding TripleAction.Strip.Radius.Fixed
variable {a : ℝ}

open scoped BoundedContinuousFunction
local notation "B" => UniformEmbedding.Boundary
local notation "Ω" => FreeSample
local notation "FM" => FiniteMeasure B
local instance : Nonempty B := ⟨pole⟩

def factor (a : ℝ) : B →ᵇ ℝ≥0 := BoundedContinuousFunction.mkOfCompact
  ⟨fun z => (exp (a/2 * (q * edgeShift z))).toNNReal,continuous_real_toNNReal.comp
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul edgeShift_cont)))⟩

def modified (a : ℝ) (μ : FM) : FM :=
  ⟨μ.toMeasure.withDensity (fun z => factor q a z),by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
    exact (factor q a).lintegral_lt_top_of_nnreal _⟩

theorem modified_cont (a : ℝ) {ν : ℕ → FM} {μ : FM} (h : Tendsto ν atTop (𝓝 μ)) :
    Tendsto (fun n => modified q a (ν n)) atTop (𝓝 (modified q a μ)) := by
  have he (m : FM) (f : B →ᵇ ℝ≥0) :
      (modified q a m).testAgainstNN f = m.testAgainstNN (factor q a * f) := by
    rw [← ENNReal.coe_inj,FiniteMeasure.testAgainstNN_coe_eq,FiniteMeasure.testAgainstNN_coe_eq]
    exact (lintegral_withDensity_eq_lintegral_mul _
      (factor q a).continuous.measurable.coe_nnreal_ennreal f.continuous.measurable.coe_nnreal_ennreal).trans
        (lintegral_congr fun z => (ENNReal.coe_mul _ _).symm)
  apply FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mpr
  intro f
  simp only [he]
  exact FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mp h _

def loss (a q r : ℝ) := a/2 * (|q| * (4*r))

def arcError (a r : ℝ) (ω : Ω) (x : ℝ) :=
  a/2 * (jointAverage A r (x,adjust A q ω) - jointAverage A r (x,ω) - q * edgeShift (edge x))

theorem arc_density (a : ℝ) (hr : 0 < r) (ω : Ω) (x : ℝ) :
    ENNReal.ofReal (lengthDensity A a r (x,adjust A q ω)) =
    ENNReal.ofReal (exp (arcError A q a r ω x)) *
      (ENNReal.ofReal (lengthDensity A a r (x,ω)) * (factor q a (edge x) : ℝ≥0∞)) := by
  have hf : (factor q a (edge x) : ℝ≥0∞) = ENNReal.ofReal (exp (a/2 * (q * edgeShift (edge x)))) := rfl
  rw [hf,lengthDensity,lengthDensity,rpow_def_of_pos hr,← exp_add,← exp_add,
    ← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  congr 2
  simp only [arcError]
  ring

theorem arc_bounds (ha : 0 < a) (hr : 0 < r) :
    ∀ᵐ ω ∂freeSource,
      ENNReal.ofReal (exp (-loss a q r)) • (modified q a (arcLength A a r ω)).toMeasure ≤
        (arcLength A a r (adjust A q ω)).toMeasure ∧
      (arcLength A a r (adjust A q ω)).toMeasure ≤
        ENNReal.ofReal (exp (loss a q r)) • (modified q a (arcLength A a r ω)).toMeasure := by
  filter_upwards [average_error A q hr,arcLength_ae A ha hr,
    adjust_push A q (arcLength_ae A ha hr)] with ω he hw h
  let F := fun z => (factor q a z : ℝ≥0∞)
  let D := fun x => ENNReal.ofReal (lengthDensity A a r (x,ω))
  have hf : Measurable F := (factor q a).continuous.measurable.coe_nnreal_ennreal
  have hd : Measurable D := (lengthDensity_meas A hr a).ennreal_ofReal.comp measurable_prodMk_right
  have heq (t : ℝ) : ENNReal.ofReal (exp t) • (modified q a (arcLength A a r ω)).toMeasure =
      (volume.withDensity (ENNReal.ofReal (exp t) • (D * (F ∘ edge)))).map edge := by
    change ENNReal.ofReal (exp t) • ((arcLength A a r ω).toMeasure.withDensity F) = _
    rw [hw,SequenceLaw.map_density_comp _ edge_cont.measurable hf,← Measure.map_smul,
      show halfLength A a r ω = volume.withDensity D from rfl,
      ← withDensity_mul volume hd (hf.comp edge_cont.measurable),
      ← withDensity_smul _ (f := D * (F ∘ edge)) (hd.mul (hf.comp edge_cont.measurable))]
  change (arcLength A a r (adjust A q ω)).toMeasure = _ at h
  rw [heq,heq,h]
  constructor <;> refine Measure.map_mono (withDensity_mono ?_) edge_cont.measurable <;>
    filter_upwards [he] with x hx
  · have hl := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 (half_pos ha).le
    rw [mul_neg] at hl
    rw [Pi.smul_apply,smul_eq_mul,arc_density A q a hr]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr hl)) le_rfl
  · have hu := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 (half_pos ha).le
    rw [Pi.smul_apply,smul_eq_mul,arc_density A q a hr]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr hu)) le_rfl

end DiskDet.DiameterGreen
