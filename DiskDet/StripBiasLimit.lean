import DiskDet.StripDiskLaw
import Mathlib.Analysis.MeanInequalities

/-! # The vanishing power bias in the strip construction

One positive moment controls the normalizing constant from above.
For the lower bound on an open event, keep only the samples whose
density is larger than a fixed number below one. Portmanteau applies
to this event in the joint space of powers and unweighted samples.
No negative moment or almost sure coupling is used.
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

variable {a p M : ℝ} {P : ProbabilityMeasure Sample}

theorem exponent_limit {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 2)) :
    Tendsto (fun n => exponent (b n)) atTop (𝓝 0) := by
  have he : Tendsto (fun n => exponent (b n)) atTop (𝓝 (exponent 2)) :=
    (tendsto_const_nhds.div (hb.pow 2) (by norm_num)).sub_const _
  simpa only [show exponent 2 = 0 by norm_num [exponent]] using he

theorem exponent_nonneg (ha : a ∈ Ioc (0:ℝ) 2) : 0 ≤ exponent a := by
  rw [exponent,sub_nonneg,le_div_iff₀ (sq_pos_of_pos ha.1)]
  nlinarith [ha.1,ha.2]

theorem mean_bound (h : Valid a P) (hp : 0 < p) (hr : exponent a ∈ Icc (0:ℝ) p)
    (hi : Integrable (fun x : Sample => x.1 ^ p) P.toMeasure)
    (hM : (∫ x, x.1 ^ p ∂P.toMeasure) ≤ M) :
    mean a P ≤ 1 + exponent a / p * M := by
  let r := exponent a / p
  have hr0 : 0 ≤ r := div_nonneg hr.1 hp.le
  have hr1 : r ≤ 1 := (div_le_one hp).mpr hr.2
  have hw : weight a ≤ᵐ[P.toMeasure] (fun x => 1 + r * x.1 ^ p) := by
    filter_upwards [h.positive] with x hx
    have hh := Real.geom_mean_le_arith_mean2_weighted hr0 (sub_nonneg.mpr hr1)
      (Real.rpow_nonneg hx.le p) (zero_le_one' ℝ) (by ring)
    rw [Real.one_rpow,mul_one,← Real.rpow_mul hx.le,show p*r = exponent a by
      unfold r; field_simp] at hh
    unfold weight
    linarith
  refine (integral_mono_ae h.moment ((integrable_const _).add (hi.const_mul r)) hw).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) (hi.const_mul r), integral_const,integral_const_mul]
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hM hr0)

theorem event_bound (h : Valid a P) {s : Set Sample} (hs : MeasurableSet s)
    {t : ℝ} (ht : 0 ≤ t) (he : ∀ x ∈ s, t * mean a P ≤ weight a x) :
    ENNReal.ofReal t * P.toMeasure s ≤ (tilted h).toMeasure s := by
  have hh : ENNReal.ofReal (mean a P) * (ENNReal.ofReal t * P.toMeasure s) ≤
      ENNReal.ofReal (mean a P) * (tilted h).toMeasure s := by
    have hU := congrArg (fun μ : Measure Sample => μ s) (unnormalize h)
    simp only [Measure.smul_apply,smul_eq_mul,withDensity_apply _ hs] at hU
    rw [← hU,
      ← mul_assoc,mul_comm (ENNReal.ofReal (mean a P)),← ENNReal.ofReal_mul ht,
      ← setLIntegral_const]
    exact setLIntegral_mono' hs fun x hx => ENNReal.ofReal_le_ofReal (he x hx)
  exact (ENNReal.mul_le_mul_left (ENNReal.ofReal_pos.mpr h.mean_pos).ne'
    ENNReal.ofReal_ne_top).mp hh

def good (G : Set Sample) (t p M : ℝ) : Set (ℝ × Sample) :=
  interior {z | z.2 ∈ G ∧ t * (1 + z.1 / p * M) < z.2.1 ^ z.1}

theorem good_zero {G : Set Sample} (hG : IsOpen G) {t : ℝ} (ht : t < 1)
    {x : Sample} (hx : 0 < x.1) (hxG : x ∈ G) : ((0:ℝ),x) ∈ good G t p M := by
  have hc : ContinuousAt (fun z : ℝ × Sample => z.2.1 ^ z.1) ((0:ℝ),x) :=
    continuous_snd.fst.continuousAt.rpow continuous_fst.continuousAt (.inl hx.ne')
  have hb : Continuous (fun z : ℝ × Sample => t * (1 + z.1 / p * M)) := by fun_prop
  apply mem_interior_iff_mem_nhds.mpr
  have hlt := (hb.tendsto ((0:ℝ),x)).eventually_lt hc (by simpa using ht)
  filter_upwards [(hG.preimage (@continuous_snd ℝ Sample _ _)).mem_nhds
    (show ((0:ℝ),x) ∈ Prod.snd ⁻¹' G from hxG),hlt] with y hy h
  exact ⟨hy,h⟩

private theorem good_bound (h : Valid a P) {G : Set Sample}
    {t : ℝ} (ht : 0 ≤ t) (hb : mean a P ≤ 1 + exponent a / p * M) :
    ENNReal.ofReal t *
      (((diracProba (exponent a)).prod P).toMeasure (good G t p M)) ≤
        (tilted h).toMeasure G := by
  let s := Prod.mk (exponent a) ⁻¹' good G t p M
  have hs : MeasurableSet s := isOpen_interior.measurableSet.preimage measurable_prodMk_left
  have hh (x) (hx : x ∈ s) : x ∈ G ∧ t * (1 + exponent a / p * M) < weight a x :=
    interior_subset (s := {z : ℝ × Sample | z.2 ∈ G ∧ t * (1 + z.1 / p * M) < z.2.1 ^ z.1})
      (a := (exponent a,x)) hx
  rw [ProbabilityMeasure.toMeasure_prod,diracProba,ProbabilityMeasure.coe_mk,Measure.dirac_prod,
    Measure.map_apply measurable_prodMk_left (show MeasurableSet (good G t p M) from isOpen_interior.measurableSet)]
  exact (event_bound h hs ht fun x hx =>
    (mul_le_mul_of_nonneg_left hb ht).trans (hh x hx).2.le).trans
      (measure_mono (fun x hx => (hh x hx).1))

theorem tilted_limit {b : ℕ → ℝ} {μ : ℕ → ProbabilityMeasure Sample}
    (ha : ∀ n, b n ∈ Ioc (0:ℝ) 2) (ht : Tendsto b atTop (𝓝 2))
    (h : ∀ n, Valid (b n) (μ n)) (hl : Tendsto μ atTop (𝓝 P))
    (hP : ∀ᵐ x ∂P.toMeasure, 0 < x.1) (hp : 0 < p)
    (hM : ∀ᶠ n in atTop, Integrable (fun x : Sample => x.1 ^ p) (μ n).toMeasure ∧
      (∫ x, x.1 ^ p ∂(μ n).toMeasure) ≤ M) :
    Tendsto (fun n => tilted (h n)) atTop (𝓝 P) := by
  have he := exponent_limit ht
  have hb : ∀ᶠ n in atTop, mean (b n) (μ n) ≤ 1 + exponent (b n) / p * M := by
    filter_upwards [he.eventually (gt_mem_nhds hp),hM] with n hn hm
    exact mean_bound (h n) hp ⟨exponent_nonneg (ha n),le_of_lt hn⟩ hm.1 hm.2
  have hu : Tendsto (fun n => (diracProba (exponent (b n))).prod (μ n)) atTop
      (𝓝 ((diracProba (0:ℝ)).prod P)) :=
    (ProbabilityMeasure.continuous_prod.tendsto _).comp
      (((continuous_diracProba.tendsto _).comp he).prodMk_nhds hl)
  apply tendsto_of_forall_isOpen_le_liminf
  intro G hG
  refine (le_liminf_iff (isCoboundedUnder_ge_of_le (x := 1) atTop (by simp))
    (by isBoundedDefault)).2 fun r hr => ?_
  obtain ⟨s,hrs,hsg⟩ := exists_between hr
  have hs : (0:ℝ) < (s:ℝ) := NNReal.coe_pos.mpr (lt_of_le_of_lt (zero_le r) hrs)
  obtain ⟨t,ht₁,ht₂⟩ := exists_between (show (r:ℝ) / s < 1 from
    (div_lt_one hs).mpr (NNReal.coe_lt_coe.mpr hrs))
  have ht₀ : 0 < t := lt_of_le_of_lt (div_nonneg r.coe_nonneg hs.le) ht₁
  have hlt : (r:ℝ≥0∞) < ENNReal.ofReal t * (s:ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul ht₀.le]
    exact ENNReal.ofReal_lt_ofReal_iff (mul_pos ht₀ hs) |>.mpr ((div_lt_iff₀ hs).mp ht₁)
  have hg : (s:ℝ≥0∞) < ((diracProba (0:ℝ)).prod P).toMeasure (good G t p M) := by
    rw [ProbabilityMeasure.toMeasure_prod,diracProba,ProbabilityMeasure.coe_mk,Measure.dirac_prod,
      Measure.map_apply measurable_prodMk_left (show MeasurableSet (good G t p M) from isOpen_interior.measurableSet)]
    have hs' := ENNReal.coe_lt_coe.mpr hsg
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hs'
    exact hs'.trans_le (measure_mono_ae (hP.mono fun _ hx => good_zero hG ht₂ hx))
  have hj := hg.trans_le (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hu isOpen_interior)
  filter_upwards [eventually_lt_of_lt_liminf hj,hb] with n hn hn'
  apply ENNReal.coe_lt_coe.mp
  rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact hlt.trans_le ((mul_le_mul_left' hn.le _).trans (good_bound (h n) ht₀.le hn'))

end DiskDet.TripleAction.Strip
