import DiskDet.SemicircleLength

/-! # The full Wick measure on the entire circle

We use normalized arclength pulled back to the real line by the Cayley
chart. The density is evaluated on both Gaussian coordinates. Its mean
one gives almost sure finiteness without a restriction on the exponent.
-/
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

variable (B : SmoothBasis) {a r : ℝ}

theorem fullDensity_mean (x : ℝ) (hr : 0 < r) (a : ℝ) :
    (∫ ω, fullDensity B a r (x,ω) ∂freeSource) = 1 := by
  unfold fullDensity freeSource
  rw [integral_prod_mul (fun ω => bulkDensity B a r (x,ω))
    (fun ω => sampleDensity a r (x,ω)), bulkDensity_mean B x hr a,
    integral_congr_ae (sampleDensity_ae x hr a),wick_mean (mean_mem x hr),one_mul]

theorem fullDensity_pos (a r : ℝ) (p : ℝ × Ω) : 0 < fullDensity B a r p :=
  mul_pos (exp_pos _) (exp_pos _)

def jac (x : ℝ) := (1+x^2)⁻¹ / π

theorem jac_pos (x : ℝ) : 0 < jac x := by unfold jac; positivity

theorem jac_cont : Continuous jac := by
  unfold jac
  fun_prop (disch := intro x; positivity)

theorem jac_integrable : Integrable jac volume :=
  integrable_inv_one_add_sq.div_const π

def lineLaw : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (jac x))

instance : IsProbabilityMeasure lineLaw := by
  constructor
  rw [lineLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal jac_integrable (ae_of_all _ fun x => (jac_pos x).le)]
  unfold jac
  rw [integral_div,integral_univ_inv_one_add_sq,div_self pi_pos.ne',ENNReal.ofReal_one]

def lineRaw (B : SmoothBasis) (a r : ℝ) (ω : Ω) :=
  lineLaw.withDensity (fun x => ENNReal.ofReal (fullDensity B a r (x,ω)))

theorem lineRaw_meas (hr : 0 < r) (a : ℝ) : Measurable (lineRaw B a r) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [lineRaw,withDensity_apply _ hs]
  exact (fullDensity_meas B hr a).ennreal_ofReal.lintegral_prod_left

theorem lineRaw_intensity (hr : 0 < r) (a : ℝ) :
    freeSource.bind (lineRaw B a r) = lineLaw := by
  ext s hs
  rw [Measure.bind_apply hs (lineRaw_meas B hr a).aemeasurable]
  simp only [lineRaw,withDensity_apply _ hs]
  rw [lintegral_lintegral_swap (f := fun x ω => ENNReal.ofReal (fullDensity B a r (x,ω)))
    (fullDensity_meas B hr a).ennreal_ofReal.aemeasurable |>.symm]
  have h (x : ℝ) : (∫⁻ ω, ENNReal.ofReal (fullDensity B a r (x,ω)) ∂freeSource) = 1 := by
    have hi : Integrable (fun ω => fullDensity B a r (x,ω)) freeSource :=
      Integrable.of_integral_ne_zero ((fullDensity_mean B x hr a).trans_ne one_ne_zero)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω => (fullDensity_pos B a r _).le),
      fullDensity_mean B x hr a,ENNReal.ofReal_one]
  simp [h]

theorem lineRaw_finite (hr : 0 < r) (a : ℝ) :
    ∀ᵐ ω ∂freeSource, IsFiniteMeasure (lineRaw B a r ω) := by
  have hm := lineRaw_meas B hr a
  have he := congrArg (fun μ : Measure ℝ => μ univ) (lineRaw_intensity B hr a)
  simp only [Measure.bind_apply MeasurableSet.univ hm.aemeasurable,measure_univ] at he
  have ht := ae_lt_top ((Measure.measurable_coe MeasurableSet.univ).comp hm)
    (he.trans_ne ENNReal.one_ne_top)
  exact ht.mono fun ω h => ⟨h⟩

def wickCircle (B : SmoothBasis) (a r : ℝ) (ω : Ω) : FiniteMeasure Boundary := by
  classical
  exact if h : IsFiniteMeasure (lineRaw B a r ω) then
    ⟨(lineRaw B a r ω).map edge,by infer_instance⟩ else 0

theorem wickCircle_ae (hr : 0 < r) (a : ℝ) :
    ∀ᵐ ω ∂freeSource, (wickCircle B a r ω : Measure Boundary) = (lineRaw B a r ω).map edge := by
  filter_upwards [lineRaw_finite B hr a] with ω h
  simp only [wickCircle,dif_pos h]
  rfl

theorem wickCircle_meas (hr : 0 < r) (a : ℝ) :
    Measurable (fun ω => (wickCircle B a r ω : Measure Boundary)) := by
  classical
  have hm := lineRaw_meas B hr a
  have hs : MeasurableSet {ω | IsFiniteMeasure (lineRaw B a r ω)} := by
    have he : {ω | IsFiniteMeasure (lineRaw B a r ω)} = {ω | lineRaw B a r ω univ < ⊤} :=
      Set.ext fun _ => ⟨fun h => h.measure_univ_lt_top,fun h => ⟨h⟩⟩
    rw [he]
    exact measurableSet_lt ((Measure.measurable_coe MeasurableSet.univ).comp hm) measurable_const
  have he : (fun ω => (wickCircle B a r ω : Measure Boundary)) =
      (fun ω => if IsFiniteMeasure (lineRaw B a r ω) then
        (lineRaw B a r ω).map edge else 0) := by
    funext ω
    by_cases h : IsFiniteMeasure (lineRaw B a r ω)
    · rw [if_pos h,wickCircle,dif_pos h]
      rfl
    · rw [if_neg h,wickCircle,dif_neg h]
      rfl
  rw [he]
  exact ((Measure.measurable_map edge edge_cont.measurable).comp hm).ite hs measurable_const

theorem wickCircle_intensity (hr : 0 < r) (a : ℝ) :
    freeSource.bind (fun ω => (wickCircle B a r ω : Measure Boundary)) = lineLaw.map edge := by
  ext s hs
  rw [Measure.bind_apply hs (wickCircle_meas B hr a).aemeasurable,
    Measure.map_apply edge_cont.measurable hs,← lineRaw_intensity B hr a,
    Measure.bind_apply (edge_cont.measurable hs) (lineRaw_meas B hr a).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [wickCircle_ae B hr a] with ω h
  rw [h,Measure.map_apply edge_cont.measurable hs]

variable {g : Boundary → ℝ} {R : ℝ}

theorem wickCircle_test (hr : 0 < r) (a : ℝ) (hg : Continuous g) :
    ∀ᵐ ω ∂freeSource, (∫ z, g z ∂(wickCircle B a r ω : Measure Boundary)) =
      ∫ x, pullTest g x * fullDensity B a r (x,ω) := by
  filter_upwards [wickCircle_ae B hr a] with ω h
  have hm : Measurable (fun x => fullDensity B a r (x,ω)) :=
    (fullDensity_meas B hr a).comp (measurable_id.prodMk measurable_const)
  rw [h,integral_map edge_cont.measurable.aemeasurable hg.aestronglyMeasurable,
    lineRaw,integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    lineLaw,integral_withDensity_eq_integral_toReal_smul jac_cont.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (jac_pos x).le,ENNReal.toReal_ofReal (fullDensity_pos B a r _).le,
    smul_eq_mul,smul_eq_mul]
  unfold jac pullTest
  field_simp

theorem outside_local (hs : LocalTest g R) {x : ℝ} (hx : x ∉ Ioc (-R) R) :
    pullTest g x = 0 := by
  have hm : Monotone angle := fun x y h =>
    mul_le_mul_of_nonneg_left (arctan_le_arctan h) (by norm_num)
  have he : angle R ≤ |angle x| := by
    by_cases h : -R < x
    · exact (hm (le_of_not_ge fun e => hx ⟨h,e⟩)).trans (le_abs_self _)
    have ht := hm (le_of_not_gt h)
    rw [show angle (-R) = -angle R by simp [angle,arctan_neg]] at ht
    exact (le_neg.mpr ht).trans (neg_le_abs _)
  have hp : |angle x| ≤ π := by
    unfold angle
    exact abs_le.mpr ⟨by linarith [neg_pi_div_two_lt_arctan x],by linarith [arctan_lt_pi_div_two x]⟩
  rw [pullTest,← turn_angle,hs _ he hp,zero_div]

theorem wickCircle_segment (hr : 0 < r) (a : ℝ) (hg : Continuous g) (hs : LocalTest g R) :
    (fun ω => ∫ z, g z ∂(wickCircle B a r ω : Measure Boundary)) =ᵐ[freeSource]
      tested R (pullTest g) (fullDensity B a r) := by
  filter_upwards [wickCircle_test B hr a hg] with ω h
  rw [h]
  unfold tested segment
  rw [← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ioc (-R) R
  · rw [indicator_of_mem hx]
  rw [indicator_of_notMem hx,outside_local hs hx,zero_mul]

end DiskDet.Semicircle
end
