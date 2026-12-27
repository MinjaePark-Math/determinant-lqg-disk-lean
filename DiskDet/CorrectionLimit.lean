import DiskDet.ModeChangeDensity
import DiskDet.ModeChangeParameters
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! # Local uniform convergence of the correction at a fixed cutoff
Averages against compactly supported triangular functions control the
pointwise log corrections. Only weak convergence is needed for the two
types of probability measures. -/

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace DiskDet.ModeChange.Translation
noncomputable section

variable {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (d : Translation P K)

/-- The distribution of the extracted harmonic coordinates. -/
def marginal : ProbabilityMeasure (Vec K) :=
  ⟨P.map d.w, Measure.isProbabilityMeasure_map d.mw.aemeasurable⟩

/-- The reference distribution with Lebesgue density `p`. -/
def referenceLaw : ProbabilityMeasure (Vec K) :=
  ⟨volume.withDensity d.p, ⟨by rw [withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, d.mass]⟩⟩

private def tent (x : Vec K) (r : ℝ) : Vec K →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y => max (r - dist y x) 0) (by fun_prop) |r| (by
      intro y
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le ((sub_le_self _ dist_nonneg).trans (le_abs_self _)) (abs_nonneg _))

private theorem tent_nonneg (x : Vec K) (r : ℝ) (y : Vec K) : 0 ≤ tent x r y :=
  le_max_right _ _

omit [IsProbabilityMeasure P] in
private theorem reference_pos (x : Vec K) {r : ℝ} (hr : 0 < r) :
    0 < ∫ y, tent x r y ∂d.referenceLaw.toMeasure := by
  rw [integral_pos_iff_support_of_nonneg (tent_nonneg x r) ((tent x r).integrable _)]
  have hs : (Function.support (tent x r)).Nonempty := by
    refine ⟨x, ?_⟩
    change max (r - dist x x) 0 ≠ 0
    rw [dist_self, sub_zero, max_eq_left hr.le]
    exact hr.ne'
  have h := (tent x r).continuous.isOpen_support.measure_pos volume hs
  exact pos_iff_ne_zero.mpr fun he =>
    h.ne' (withDensity_absolutelyContinuous' d.mp.aemeasurable (ae_of_all _ d.pos) he)

private theorem pair_bound {C : ℝ} (hc : d.Controlled (fun u => C * ‖u‖))
    (x y : Vec K) :
    |Real.log (d.correction y) - Real.log (d.correction x)| ≤ C * dist y x := by
  simpa only [add_sub_cancel, dist_eq_norm] using
    d.log_bias hc (fun u => by rw [norm_neg]) x (y-x)

/-- Test the marginal and reference measures against the same tent function.
Their ratio of expectations is a local average of the correction. -/
private theorem average_bound {C : ℝ} (hC : 0 ≤ C) (hc : d.Controlled (fun u => C * ‖u‖))
    (x : Vec K) {r : ℝ} (hr : 0 < r) :
    let q := (∫ y, tent x r y ∂d.marginal.toMeasure) /
      (∫ y, tent x r y ∂d.referenceLaw.toMeasure)
    0 < q ∧ |Real.log q - Real.log (d.correction x)| ≤ C*r := by
  intro q
  let μ := d.referenceLaw.toMeasure
  let ν := d.marginal.toMeasure
  let f := tent x r
  let b := Real.log (d.correction x)
  have he : ν = μ.withDensity d.Z := d.density
  have hf : ∀ᵐ y ∂μ, d.Z y < ⊤ := ae_of_all _ (d.Z_finite hc)
  have hi : Integrable (fun y => d.correction y * f y) μ :=
    (integrable_withDensity_iff_integrable_smul' d.measurable_Z hf).mp
      (he ▸ (f.integrable ν) : Integrable (⇑f) (μ.withDensity d.Z))
  have hq : q = (∫ y, d.correction y * f y ∂μ) / (∫ y, f y ∂μ) := by
    change (∫ y, f y ∂ν) / _ = _
    rw [he, integral_withDensity_eq_integral_toReal_smul d.measurable_Z hf]
    rfl
  have hbm (y) : Real.exp (b - C*r) * f y ≤ d.correction y * f y ∧
      d.correction y * f y ≤ Real.exp (b + C*r) * f y := by
    by_cases hy : dist y x < r
    · have hb := abs_le.mp ((d.pair_bound hc x y).trans
        (mul_le_mul_of_nonneg_left hy.le hC))
      change -(C*r) ≤ Real.log (d.correction y) - b ∧ _ at hb
      have h₁ : b - C*r ≤ Real.log (d.correction y) := by linarith
      have h₂ : Real.log (d.correction y) ≤ b + C*r := by unfold b; linarith
      have h₃ := Real.exp_le_exp.mpr h₁
      have h₄ := Real.exp_le_exp.mpr h₂
      rw [Real.exp_log (d.correction_pos hc _)] at h₃ h₄
      exact ⟨mul_le_mul_of_nonneg_right h₃ (tent_nonneg x r y),
        mul_le_mul_of_nonneg_right h₄ (tent_nonneg x r y)⟩
    · have hz : f y = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_gt hy))
      simp [hz]
  have hp : 0 < ∫ y, f y ∂μ := d.reference_pos x hr
  have hl : Real.exp (b - C*r) ≤ q := by
    rw [hq, le_div_iff₀ hp, ← integral_const_mul]
    exact integral_mono ((f.integrable _).const_mul _) hi fun y => (hbm y).1
  have hu : q ≤ Real.exp (b + C*r) := by
    rw [hq, div_le_iff₀ hp, ← integral_const_mul]
    exact integral_mono hi ((f.integrable _).const_mul _) fun y => (hbm y).2
  have hpos := (Real.exp_pos _).trans_le hl
  have h₁ := Real.log_le_log (Real.exp_pos _) hl
  have h₂ := Real.log_le_log hpos hu
  rw [Real.log_exp] at h₁ h₂
  exact ⟨hpos, abs_le.mpr (by change -(C*r) ≤ Real.log q - b ∧ Real.log q - b ≤ C*r
                              constructor <;> linarith)⟩

variable {ι : Type*} {l : Filter ι} {Α : ι → Type*} [∀ i, MeasurableSpace (Α i)]
    {Q : ∀ i, Measure (Α i)} [∀ i, IsProbabilityMeasure (Q i)]
    (a : ∀ i, Translation (Q i) K)

/-- At a fixed point, use weak convergence twice and then shrink the tent. -/
theorem log_correction_tendsto {C : ℝ} (hC : 0 ≤ C)
    (hc : d.Controlled (fun u => C * ‖u‖))
    (ha : ∀ᶠ i in l, (a i).Controlled (fun u => C * ‖u‖))
    (hμ : Tendsto (fun i => (a i).referenceLaw) l (𝓝 d.referenceLaw))
    (hν : Tendsto (fun i => (a i).marginal) l (𝓝 d.marginal)) (x : Vec K) :
    Tendsto (fun i => Real.log ((a i).correction x)) l (𝓝 (Real.log (d.correction x))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let r := ε / (4*(C+1))
  have hr : 0 < r := by unfold r; positivity
  have hs : C*r < ε/4 := by
    unfold r
    field_simp
    linarith
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν (tent x r)).div
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ (tent x r))
    (d.reference_pos x hr).ne'
  obtain ⟨hpos, hb⟩ := d.average_bound hC hc x hr
  filter_upwards [ha, Metric.tendsto_nhds.mp (ht.log hpos.ne') (ε/2) (half_pos hε)]
    with i hi hdiff
  have hbi := ((a i).average_bound hC hi x hr).2
  rw [Real.dist_eq] at hdiff ⊢
  rw [abs_le] at hb hbi
  rw [Pi.div_apply] at hdiff
  rw [abs_lt] at hdiff ⊢
  constructor <;> linarith

private theorem along {x : Vec K} {y : ι → Vec K} (hy : Tendsto y l (𝓝 x))
    {b C : ℝ} (ha : ∀ᶠ i in l, (a i).Controlled (fun u => C * ‖u‖))
    (hp : Tendsto (fun i => Real.log ((a i).correction x)) l (𝓝 b)) :
    Tendsto (fun i => (a i).correction (y i)) l (𝓝 (Real.exp b)) := by
  have hdist : Tendsto (fun i => C * dist (y i) x) l (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul
      (tendsto_iff_dist_tendsto_zero.mp hy)
  have hlog : Tendsto (fun i => Real.log ((a i).correction (y i))) l (𝓝 b) := by
    have h := ha.mono fun i hi => abs_le.mp ((a i).pair_bound hi x (y i))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using hp.sub hdist :
        Tendsto (fun i => Real.log ((a i).correction x) - C*dist (y i) x) l (𝓝 b))
      (by simpa only [add_zero] using hp.add hdist :
        Tendsto (fun i => Real.log ((a i).correction x) + C*dist (y i) x) l (𝓝 b))
    · exact h.mono fun i hi => by linarith [hi.1]
    · exact h.mono fun i hi => by linarith [hi.2]
  exact ((Real.continuous_exp.tendsto b).comp hlog).congr'
    (ha.mono fun i hi => Real.exp_log ((a i).correction_pos hi _))

/-- Appendix C.2. Weak convergence of the mode marginals and their reference
laws suffices under a common local bound on the translation cost. The
underlying probability spaces may vary with the parameter. -/
theorem correction_limit {C : ℝ} (hC : 0 ≤ C)
    (hc : d.Controlled (fun u => C * ‖u‖))
    (ha : ∀ᶠ i in l, (a i).Controlled (fun u => C * ‖u‖))
    (hμ : Tendsto (fun i => (a i).referenceLaw) l (𝓝 d.referenceLaw))
    (hν : Tendsto (fun i => (a i).marginal) l (𝓝 d.marginal)) :
    TendstoLocallyUniformly (fun i => (a i).correction) d.correction l := by
  apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
  intro x
  have hy : Tendsto Prod.snd (l ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
  have h₁ := along (fun _ : ι × Vec K => d) hy (Eventually.of_forall fun _ => hc)
    (tendsto_const_nhds (x := Real.log (d.correction x)))
  have h₂ := along (fun p : ι × Vec K => a p.1) hy (tendsto_fst.eventually ha)
    ((d.log_correction_tendsto a hC hc ha hμ hν x).comp tendsto_fst)
  exact (h₁.prodMk_nhds h₂).mono_right (nhds_le_uniformity _)

open ProbabilityTheory Gaussian

private def affine (c : Charges) (x : Vec K) : Vec K :=
  fun j => (1 / c.r) * x j + center c.r c.β j

private theorem measurable_affine (c : Charges) :
    Measurable (affine (K := K) c) := by unfold affine; fun_prop

omit [IsProbabilityMeasure P] in
private theorem reference_map (c : Charges) (hp : d.p = gaussianDensity c) :
    d.referenceLaw.toMeasure = (modes 1 0).map (affine c) := by
  let b := center c.r c.β (K := K)
  have he : affine (K := K) c =
      (fun x : Vec K => fun j => x j + b j) ∘
      (fun x : Vec K => fun j => 1 / c.r * x j) := rfl
  change volume.withDensity d.p = _
  rw [hp, gaussianDensity_law, he, ← Measure.map_map (by fun_prop) (by fun_prop),
    rescale_modes (by norm_num) c.hr]
  unfold modes
  rw [Measure.pi_map_pi (f := fun i => fun x : ℝ => x + b i) (fun _ => by fun_prop)]
  simp [gaussianReal_map_add_const, b]

omit [IsProbabilityMeasure P] [∀ i, IsProbabilityMeasure (Q i)] in
/-- An explicit coupling by a standard Gaussian vector proves convergence
of the shifted Gaussian reference law as the parameters vary. -/
theorem gaussian_reference_limit [l.IsCountablyGenerated]
    (c : Charges) (b : ι → Charges)
    (hp : d.p = gaussianDensity c) (hp' : ∀ i, (a i).p = gaussianDensity (b i))
    (hr : Tendsto (fun i => (b i).r) l (𝓝 c.r))
    (hβ : Tendsto (fun i => (b i).β) l (𝓝 c.β)) :
    Tendsto (fun i => (a i).referenceLaw) l (𝓝 d.referenceLaw) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let μ := modes 1 (0 : Vec K)
  letI : IsProbabilityMeasure μ := by unfold μ modes; infer_instance
  have he (i) : ∫ y, f y ∂(a i).referenceLaw.toMeasure = ∫ x, f (affine (b i) x) ∂μ := by
    rw [(a i).reference_map (b i) (hp' i)]
    exact integral_map (measurable_affine _).aemeasurable f.continuous.aestronglyMeasurable
  have he' : ∫ y, f y ∂d.referenceLaw.toMeasure = ∫ x, f (affine c x) ∂μ := by
    rw [d.reference_map c hp]
    exact integral_map (measurable_affine _).aemeasurable f.continuous.aestronglyMeasurable
  simp_rw [he, he']
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
    (Eventually.of_forall fun i =>
      (f.continuous.measurable.comp (measurable_affine _)).aestronglyMeasurable)
    (Eventually.of_forall fun i => ae_of_all _ fun x => f.norm_coe_le_norm _)
    (integrable_const _) (ae_of_all _ fun x => ?_)
  apply (f.continuous.tendsto _).comp
  apply tendsto_pi_nhds.mpr
  intro j
  exact ((tendsto_const_nhds.div hr c.hr.ne').mul tendsto_const_nhds).add
    ((hβ.div hr c.hr.ne').mul tendsto_const_nhds)

/-- A harmonic test evaluated on the unit circle. -/
def evaluate (x : Vec K) (z : ↥(Metric.sphere (0 : ℂ) 1)) : ℝ := polynomial x z.val

private def weightSum (K : ℕ) : ℝ :=
  ∑ j : Fin K, Real.sqrt (2 / degree j)

private theorem weightSum_nonneg (K) : 0 ≤ weightSum K :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

private theorem polynomial_bound (x : Vec K) (z : ↥(Metric.sphere (0 : ℂ) 1)) :
    |evaluate x z| ≤ weightSum K * ‖x‖ := by
  have hz : ‖z.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using z.property
  rw [evaluate, polynomial, weightSum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have h₁ : |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x j
  have h₂ : |basisValue j z.val| ≤ Real.sqrt (2 / degree j) := by
    rw [basisValue, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_of_le_one_right (Real.sqrt_nonneg _)
    have h : ‖z.val ^ degree j‖ = 1 := by rw [norm_pow, hz, one_pow]
    split
    · exact (Complex.abs_re_le_norm _).trans h.le
    · exact (Complex.abs_im_le_norm _).trans h.le
  rw [abs_mul, mul_comm]
  exact mul_le_mul h₂ h₁ (abs_nonneg _) (Real.sqrt_nonneg _)

/-- The input data in Appendix C for three marks. The charge relation,
shifted Gaussian reference, and translated perimeter functional are
specified, with no regularity hypothesis on the corrections. -/
def PerimeterModel (c : Charges) : Prop :=
  0 < c.β ∧ c.r = boundaryCharge c.β ∧ d.p = gaussianDensity c ∧
    ∃ ν : Ω → ProbabilityMeasure (↥(Metric.sphere (0 : ℂ) 1)), ∀ ω x,
      d.R (ω,x) = ENNReal.ofReal ((∫ z, Real.exp (speed c.r c.β * evaluate x z)
        ∂(ν ω).toMeasure) ^ (4 / c.β^2 - 2 : ℝ))

private def logCost (c : Charges) (K : ℕ) : ℝ :=
  |4 / c.β^2 - 2| * (speed c.r c.β * weightSum K)

omit [IsProbabilityMeasure P] in
private theorem model_control {c : Charges} (h : d.PerimeterModel c)
    {C : ℝ} (hC : logCost c K ≤ C) : d.Controlled (fun u => C * ‖u‖) := by
  obtain ⟨hβ, _, _, ν, hR⟩ := h
  have hs : 0 ≤ speed c.r c.β := by
    have := c.hr
    unfold speed
    positivity
  have hmeas (x : Vec K) : Measurable (evaluate x) := by
    unfold evaluate polynomial basisValue
    apply Finset.measurable_sum
    intro j _
    by_cases hi : j.val % 2 = 0
    · simp only [if_pos hi]; fun_prop
    · simp only [if_neg hi]; fun_prop
  have hadd (x u : Vec K) (z) : evaluate (x+u) z = evaluate x z + evaluate u z := by
    simp only [evaluate, polynomial, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hctrl := d.controlled_perimeter hs (fun ω => (ν ω).toMeasure) evaluate
    (fun u => weightSum K * ‖u‖) hmeas hadd polynomial_bound hR
  intro ω x u
  apply (hctrl ω x u).trans
  apply mul_le_mul_of_nonneg_right _ bot_le
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  simpa only [logCost, mul_assoc] using mul_le_mul_of_nonneg_right hC (norm_nonneg u)

/-- The final assertion of Lemma C.2. The weak convergence of the retained
disk modes is the probabilistic input. Gaussian reference convergence and
a uniform bound on the variation of the logarithm are derived here. -/
theorem critical_correction_limit [l.IsCountablyGenerated]
    (c : Charges) (b : ι → Charges) (hc : d.PerimeterModel c)
    (ha : ∀ i, (a i).PerimeterModel (b i)) (hcrit : c.β = 2)
    (hβ : Tendsto (fun i => (b i).β) l (𝓝 2))
    (hν : Tendsto (fun i => (a i).marginal) l (𝓝 d.marginal)) :
    TendstoLocallyUniformly (fun i => (a i).correction) d.correction l := by
  rw [← hcrit] at hβ
  have hr : Tendsto (fun i => (b i).r) l (𝓝 c.r) := by
    simp_rw [fun i => (ha i).2.1, hc.2.1, boundaryCharge]
    exact (tendsto_const_nhds.div hβ hc.1.ne').add (hβ.div_const _)
  have hμ := d.gaussian_reference_limit a c b hc.2.2.1 (fun i => (ha i).2.2.1) hr hβ
  have ht : Tendsto (fun i => logCost (b i) K) l (𝓝 (logCost c K)) := by
    unfold logCost speed
    exact (((tendsto_const_nhds.div (hβ.pow 2) (pow_ne_zero _ hc.1.ne')).sub
      tendsto_const_nhds).abs).mul (((hβ.mul hr).div_const _).mul tendsto_const_nhds)
  have hpos : 0 ≤ logCost c K := by
    have := hc.1
    have := c.hr
    have := weightSum_nonneg K
    unfold logCost speed
    positivity
  have hlt : logCost c K < logCost c K + 1 := by linarith
  apply d.correction_limit a (hpos.trans hlt.le) (d.model_control hc hlt.le) _ hμ hν
  exact (ht.eventually_lt_const hlt).mono fun i hi => (a i).model_control (ha i) hi.le

end
end DiskDet.ModeChange.Translation
