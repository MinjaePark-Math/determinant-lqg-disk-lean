import DiskDet.StripLimit
import DiskDet.ThreePointWeight

/-! # Deterministic length conversions in the original chart

The factor can vary with the exponent. Its power cancels from the
normalized density, while the unit field retains the logarithmic shift.
-/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Strip
open Sobolev ModeChange MobiusChart CriticalLocalization PerimeterDraw NearCritical
open UniformEmbedding SequenceLaw TwoCharge
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

variable {a : ℝ} {k : ℝ≥0} {P : ProbabilityMeasure Sample}

def multiply (k : ℝ≥0) (x : Sample) : Sample := (k * x.1,x.2)

theorem multiply_meas (k : ℝ≥0) : Measurable (multiply k) :=
  (measurable_const.mul measurable_fst).prodMk measurable_snd

def rescale (k : ℝ≥0) (P : ProbabilityMeasure Sample) :=
  P.map (multiply_meas k).aemeasurable

theorem power_change (a : ℝ) (k : ℝ≥0) {x : Sample} (hx : 0 < x.1) :
    weight a (multiply k x) = (k:ℝ) ^ exponent a * weight a x :=
  Real.mul_rpow k.coe_nonneg hx.le

theorem Valid.rescale (h : Valid a P) (hk : 0 < k) : Valid a (rescale k P) := by
  constructor
  · rw [Strip.rescale,ProbabilityMeasure.toMeasure_map]
    apply (ae_map_iff (multiply_meas k).aemeasurable
      (measurableSet_lt measurable_const measurable_fst)).mpr
    exact h.positive.mono fun _ hx => mul_pos (NNReal.coe_pos.mpr hk) hx
  · rw [Strip.rescale,ProbabilityMeasure.toMeasure_map,
      integrable_map_measure (weight_meas a).aestronglyMeasurable (multiply_meas k).aemeasurable]
    exact (h.moment.const_mul ((k:ℝ) ^ exponent a)).congr
      (h.positive.mono fun _ hx => (power_change a k hx).symm)

theorem tilted_rescale (h : Valid a P) (hk : 0 < k) :
    tilted (h.rescale hk) = rescale k (tilted h) := by
  apply ProbabilityMeasure.toMeasure_injective
  let w := fun x => ENNReal.ofReal (weight a x)
  let d := ENNReal.ofReal ((k:ℝ) ^ exponent a)
  have hw : Measurable w := (weight_meas a).ennreal_ofReal
  have hd := Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hk) (exponent a)
  have he : w ∘ multiply k =ᵐ[P.toMeasure] fun x => d * w x := by
    filter_upwards [h.positive] with x hx
    simp only [Function.comp_apply,w,d,power_change a k hx,ENNReal.ofReal_mul hd.le]
  change (P.toMeasure.map (multiply k)).withDensity
    (DiskDet.Boundary.normalize (P.toMeasure.map (multiply k)) w) =
    (P.toMeasure.withDensity (DiskDet.Boundary.normalize P.toMeasure w)).map (multiply k)
  rw [← Change.ThreePoint.map_normalized P.toMeasure (multiply_meas k) hw]
  apply congrArg (Measure.map _)
  apply withDensity_congr_ae
  filter_upwards [he] with x hx
  unfold DiskDet.Boundary.normalize
  rw [hx,lintegral_congr_ae he,lintegral_const_mul _ hw]
  exact ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top

theorem disk_rescale (h : Valid a P) (hk : 0 < k) :
    disk (h.rescale hk) = centered a k (disk h) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [disk,ProbabilityMeasure.toMeasure_map,tilted_rescale h hk,centered,disk,ProbabilityMeasure.toMeasure_map,
    rescale,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (unit_meas a) (multiply_meas k),
    Measure.map_map (centerShift_cont a k).measurable (unit_meas a)]
  apply Measure.map_congr
  have hac : (tilted h).toMeasure ≪ P.toMeasure := withDensity_absolutelyContinuous _ _
  filter_upwards [hac.ae_le h.positive] with x hx
  refine Prod.ext ?_ rfl
  simp only [Function.comp_apply,unit,multiply,centerShift,
    Real.log_mul (NNReal.coe_pos.mpr hk).ne' hx.ne']
  module

/-- The near-critical scale acts on the raw perimeter. The limiting
field is in the original embedding, before selecting boundary points. -/
theorem scaled_limit {p M : ℝ} {b : ℕ → ℝ} {μ : ℕ → ProbabilityMeasure Sample}
    (ha : ∀ n, 0 < b n) (hs : ∀ n, b n < 2) (ht : Tendsto b atTop (𝓝 2))
    (h : ∀ n, Valid (b n) (μ n))
    (hl : Tendsto (fun n => rescale (criticalScale (b n)) (μ n)) atTop (𝓝 P))
    (hP : ∀ᵐ x ∂P.toMeasure, 0 < x.1) (hp : 0 < p)
    (hM : ∀ᶠ n in atTop,
      let R := rescale (criticalScale (b n)) (μ n)
      Integrable (fun x : Sample => x.1 ^ p) R.toMeasure ∧
      (∫ x, x.1 ^ p ∂R.toMeasure) ≤ M) :
    Tendsto (fun n => centered (b n) (criticalScale (b n)) (disk (h n))) atTop
      (𝓝 (disk (valid_two hP))) := by
  have hv := disk_limit (fun n => ⟨ha n,(hs n).le⟩) ht
    (fun n => (h n).rescale (criticalScale_pos (hs n))) hl hP hp hM
  exact hv.congr' (Eventually.of_forall fun n => disk_rescale (h n) (criticalScale_pos (hs n)))

end DiskDet.TripleAction.Strip
