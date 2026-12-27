import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! # Critical passage of the translation identity

We record each field together with the value of its density. The two
bounded tests only use weak convergence of these joint observations.
The density itself need not be bounded, and it can change with the index.
-/

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction NNReal ENNReal

noncomputable section
namespace DiskDet.ModeChange.Critical

variable {E : Type*} [MetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} {l : Filter ι} [l.NeBot]

/-- Record a field jointly with the value of the current density. -/
def joint (μ : ProbabilityMeasure E) {D : E → ℝ≥0} (hD : Measurable D) :
    ProbabilityMeasure (E × ℝ≥0) := μ.map (measurable_id.prodMk hD).aemeasurable

def cut (t : ℝ≥0) : ℝ := 1 / (1 + (t : ℝ))

def ratio (t : ℝ≥0) : ℝ := (t : ℝ) * cut t

theorem cut_pos (t : ℝ≥0) : 0 < cut t := by
  unfold cut
  positivity

theorem cut_continuous : Continuous cut := by
  unfold cut
  exact continuous_const.div (continuous_const.add NNReal.continuous_coe)
    (fun t => by positivity)

theorem ratio_continuous : Continuous ratio := NNReal.continuous_coe.mul cut_continuous

theorem cut_bound (t : ℝ≥0) : cut t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(cut_pos t).le, (div_le_iff₀ (by positivity : (0 : ℝ) < 1 + (t : ℝ))).mpr (by simp)⟩

theorem ratio_bound (t : ℝ≥0) : ratio t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold ratio cut
  rw [← mul_div_assoc, mul_one]
  exact ⟨by positivity, (div_le_iff₀ (by positivity : (0 : ℝ) < 1 + (t : ℝ))).mpr (by simp)⟩

omit [MetricSpace E] [SecondCountableTopology E] [BorelSpace E] in
private theorem bounded_density (μ : ProbabilityMeasure E) (D : E → ℝ≥0) {g : ℝ≥0 → ℝ}
    (hb : ∀ t, g t ∈ Set.Icc (0 : ℝ) 1) :
    IsFiniteMeasure (μ.toMeasure.withDensity (fun x => ENNReal.ofReal (g (D x)))) := by
  apply isFiniteMeasure_withDensity
  refine ne_top_of_le_ne_top (b := ∫⁻ _ : E, (1 : ℝ≥0∞) ∂μ.toMeasure) (by simp) ?_
  exact lintegral_mono fun x => by simpa using ENNReal.ofReal_le_ofReal (hb (D x)).2

omit [SecondCountableTopology E] [l.NeBot] in
/-- A bounded continuous test on the joint space yields convergence of
the two finite weighted measures tested against f. -/
theorem bounded_limit {μs : ι → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    {Ds : ι → E → ℝ≥0} {D : E → ℝ≥0}
    (hs : ∀ i, Measurable (Ds i)) (hD : Measurable D)
    (h : Tendsto (fun i => joint (μs i) (hs i)) l (𝓝 (joint μ hD)))
    {g : ℝ≥0 → ℝ} (hc : Continuous g) (hb : ∀ t, g t ∈ Set.Icc (0 : ℝ) 1)
    (f : E →ᵇ ℝ) :
    Tendsto (fun i => ∫ x, f x ∂(μs i).toMeasure.withDensity
      (fun x => ENNReal.ofReal (g (Ds i x)))) l
      (𝓝 (∫ x, f x ∂μ.toMeasure.withDensity (fun x => ENNReal.ofReal (g (D x))))) := by
  let F : (E × ℝ≥0) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => g z.2 * f z.1) (by fun_prop) ‖f‖ (by
      intro z
      rw [norm_mul, Real.norm_of_nonneg (hb z.2).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hb z.2).2).trans (f.norm_coe_le_norm _))
  have he (ν : ProbabilityMeasure E) {d : E → ℝ≥0} (hd : Measurable d) :
      (∫ z, F z ∂(joint ν hd).toMeasure) =
      ∫ x, f x ∂ν.toMeasure.withDensity (fun x => ENNReal.ofReal (g (d x))) := by
    rw [joint, ProbabilityMeasure.toMeasure_map,
      integral_map (measurable_id.prodMk hd).aemeasurable F.continuous.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change g (d x) * f x = (ENNReal.ofReal (g (d x))).toReal • f x
      rw [ENNReal.toReal_ofReal (hb (d x)).1, smul_eq_mul]
  simpa only [he] using ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h F

omit [MetricSpace E] [SecondCountableTopology E] [BorelSpace E] in
theorem cutoff_iff (μ ν : Measure E) {D : E → ℝ≥0} (hD : Measurable D) :
    ν = μ.withDensity (fun x => (D x : ℝ≥0∞)) ↔
    ν.withDensity (fun x => ENNReal.ofReal (cut (D x))) =
      μ.withDensity (fun x => ENNReal.ofReal (ratio (D x))) := by
  let w := fun x => ENNReal.ofReal (cut (D x))
  have hw : Measurable w := (cut_continuous.measurable.comp hD).ennreal_ofReal
  have hd : Measurable (fun x => (D x : ℝ≥0∞)) := by fun_prop
  have he : μ.withDensity (fun x => ENNReal.ofReal (ratio (D x))) =
      (μ.withDensity (fun x => (D x : ℝ≥0∞))).withDensity w := by
    rw [← withDensity_mul μ hd hw]
    congr 1
    funext x
    rw [ratio, ENNReal.ofReal_mul (D x).coe_nonneg, ENNReal.ofReal_coe_nnreal]
    rfl
  rw [he]
  constructor
  · rintro rfl
    rfl
  · intro h
    have cancel (ρ : Measure E) :
        (ρ.withDensity w).withDensity (fun x => (w x)⁻¹) = ρ :=
      withDensity_inv_same hw (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (cut_pos (D x))).ne')
        (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)
    exact (cancel ν).symm.trans ((congrArg (fun ρ : Measure E =>
      ρ.withDensity (fun x => (w x)⁻¹)) h).trans (cancel _))

omit [SecondCountableTopology E] in
/-- The density identity persists at the critical parameter. For the
application ν is the image of μ by the translation, and likewise at every
approximating parameter. -/
theorem identity_limit {μs νs : ι → ProbabilityMeasure E} {μ ν : ProbabilityMeasure E}
    {Ds : ι → E → ℝ≥0} {D : E → ℝ≥0}
    (hs : ∀ i, Measurable (Ds i)) (hD : Measurable D)
    (hμ : Tendsto (fun i => joint (μs i) (hs i)) l (𝓝 (joint μ hD)))
    (hν : Tendsto (fun i => joint (νs i) (hs i)) l (𝓝 (joint ν hD)))
    (ht : ∀ i, (νs i).toMeasure = (μs i).toMeasure.withDensity
      (fun x => (Ds i x : ℝ≥0∞))) :
    ν.toMeasure = μ.toMeasure.withDensity (fun x => (D x : ℝ≥0∞)) := by
  apply (cutoff_iff _ _ hD).mpr
  letI := bounded_density ν D cut_bound
  letI := bounded_density μ D ratio_bound
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hc := bounded_limit hs hD hν cut_continuous cut_bound f
  have hr := bounded_limit hs hD hμ ratio_continuous ratio_bound f
  apply tendsto_nhds_unique hc
  apply hr.congr'
  filter_upwards with i
  rw [(cutoff_iff _ _ (hs i)).mp (ht i)]

variable {B : Type*} [MetricSpace B]
  [MeasurableSpace B] [BorelSpace B]

/-- Law of the parameter and disk, so the limit hypothesis can be stated once. -/
def paired (β : B) (μ : ProbabilityMeasure E) : ProbabilityMeasure (B × E) :=
  μ.map (measurable_const (a := β) |>.prodMk measurable_id).aemeasurable

private theorem paired_map (β : B) (μ : ProbabilityMeasure E)
    {F : B × E → E × ℝ≥0} (hF : Continuous F)
    {T : E → E} {D : E → ℝ≥0} (hT : Measurable T) (hD : Measurable D)
    (he : ∀ x, F (β, x) = (T x, D (T x))) :
    (paired β μ).map hF.measurable.aemeasurable =
      joint (μ.map hT.aemeasurable) hD := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [paired, joint, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hF.measurable (measurable_const.prodMk measurable_id),
    Measure.map_map (measurable_id.prodMk hD) hT]
  congr 1
  funext x
  exact he x

/-- If the translation and its density vary continuously with parameter
and record, joint convergence of parameter and record suffices for the
critical translation formula. -/
theorem translation_limit {μs : ι → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    {βs : ι → B} {β : B}
    (h : Tendsto (fun i => paired (βs i) (μs i)) l (𝓝 (paired β μ)))
    {T : B × E → E} {D : B × E → ℝ≥0} (hT : Continuous T) (hD : Continuous D)
    (ht : ∀ i, (μs i).toMeasure.map (fun x => T (βs i, x)) =
      (μs i).toMeasure.withDensity (fun x => (D (βs i, x) : ℝ≥0∞))) :
    μ.toMeasure.map (fun x => T (β, x)) =
      μ.toMeasure.withDensity (fun x => (D (β, x) : ℝ≥0∞)) := by
  have md (a : B) : Measurable (fun x => D (a, x)) :=
    hD.measurable.comp (measurable_const.prodMk measurable_id)
  have mt (a : B) : Measurable (fun x => T (a, x)) :=
    hT.measurable.comp (measurable_const.prodMk measurable_id)
  have h₀ : Tendsto (fun i => joint (μs i) (md (βs i))) l (𝓝 (joint μ (md β))) := by
    have hF : Continuous (fun z : B × E => (z.2, D z)) := by fun_prop
    have he (a : B) (ν : ProbabilityMeasure E) :
        (paired a ν).map hF.measurable.aemeasurable = joint ν (md a) := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [paired, joint, ProbabilityMeasure.toMeasure_map]
      rw [Measure.map_map hF.measurable (measurable_const.prodMk measurable_id)]
      rfl
    simpa only [Function.comp_def, he] using
      ((ProbabilityMeasure.continuous_map hF).tendsto _).comp h
  have h₁ : Tendsto (fun i => joint ((μs i).map (mt (βs i)).aemeasurable) (md (βs i))) l
      (𝓝 (joint (μ.map (mt β).aemeasurable) (md β))) := by
    have hF : Continuous (fun z : B × E => (T z, D (z.1, T z))) := by fun_prop
    have he (a : B) (ν : ProbabilityMeasure E) :
        (paired a ν).map hF.measurable.aemeasurable =
          joint (ν.map (mt a).aemeasurable) (md a) :=
      paired_map a ν hF (mt a) (md a) (fun _ => rfl)
    simpa only [Function.comp_def, he] using
      ((ProbabilityMeasure.continuous_map hF).tendsto _).comp h
  exact identity_limit _ _ h₀ h₁ ht

end DiskDet.ModeChange.Critical
