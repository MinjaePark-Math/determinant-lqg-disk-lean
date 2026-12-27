import DiskDet.SemicircleRetainedGap

/-! # The price of cutting off the pole and the high radial paths -/
open MeasureTheory Real Filter Topology Set
open scoped ENNReal
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.Chart UniformEmbedding Barrier
local notation "Ω" => FreeSample
local notation "Pairs" => ℝ × ℝ
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 100000

variable (B : SmoothBasis) {a b r s x y C : ℝ} {k l : ℕ}

variable {f : ℝ → ℝ≥0∞}

def jacTest (f : ℝ → ℝ≥0∞) (x : ℝ) := ENNReal.ofReal (jac x) * f x

theorem jacTest_meas (hf : Measurable f) : Measurable (jacTest f) :=
  jac_cont.measurable.ennreal_ofReal.mul hf

theorem jacTest_unit (hf : ∀ x, f x ≤ 1) (x : ℝ) : jacTest f x ≤ 1 := by
  apply mul_le_one' _ (hf x)
  rw [ENNReal.ofReal_le_one]
  unfold jac
  exact div_le_one_of_le₀ ((inv_le_one_of_one_le₀ (by nlinarith : 1 ≤ 1 + x^2)).trans
    (by linarith [Real.pi_gt_three])) Real.pi_pos.le

def lineTest (B : SmoothBasis) (a r : ℝ) (f : ℝ → ℝ≥0∞) (ω : Ω) :=
  ∫⁻ x, ENNReal.ofReal (fullDensity B a r (x,ω)) * f x ∂lineLaw

theorem lineTest_meas (hr : 0 < r) (a : ℝ) (hf : Measurable f) :
    Measurable (lineTest B a r f) :=
  ((fullDensity_meas B hr a).ennreal_ofReal.mul (hf.comp measurable_fst)).lintegral_prod_left'

theorem lineTest_eq (hr : 0 < r) (a : ℝ) (hf : Measurable f) (ω : Ω) :
    lineTest B a r f ω = ∫⁻ x, f x ∂lineRaw B a r ω := by
  unfold lineRaw
  exact (lintegral_withDensity_eq_lintegral_mul _
    ((fullDensity_meas B hr a).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal hf).symm

theorem lineTest_finite (hr : 0 < r) (a : ℝ) (hf : Measurable f) (hf' : ∀ x, f x ≤ 1) :
    ∀ᵐ ω ∂freeSource, lineTest B a r f ω ≠ ⊤ := by
  filter_upwards [lineRaw_finite B hr a] with ω h
  rw [lineTest_eq B hr a hf ω]
  have he := lintegral_mono (μ := lineRaw B a r ω) (g := fun _ => 1) hf'
  rw [lintegral_const,one_mul] at he
  exact (he.trans_lt (measure_lt_top _ _)).ne

theorem retained_restrict (hr : 0 < r) (a b C : ℝ) (l : ℕ) (hf : Measurable f) (ω : Ω) :
    retainedTest B a b C r l (jacTest f) ω =
      ∫⁻ x, (Ioc (-C) C).indicator (fun z => retained B a b r l (z,ω) * f z) x ∂lineLaw := by
  have hm : Measurable (fun z => retained B a b r l (z,ω) * f z) :=
    ((retained_meas B hr a b l).comp (measurable_id.prodMk measurable_const)).mul hf
  rw [lineLaw,lintegral_withDensity_eq_lintegral_mul _ jac_cont.measurable.ennreal_ofReal
    (hm.indicator measurableSet_Ioc)]
  unfold retainedTest segment
  rw [← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr_ae
  apply ae_of_all
  intro x
  by_cases h : x ∈ Ioc (-C) C <;> simp [h,jacTest,mul_left_comm]

theorem lineTest_close (hr : 0 < r) (a b C : ℝ) (l : ℕ)
    (hf : Measurable f) (hf' : ∀ x, f x ≤ 1) :
    ∀ᵐ ω ∂freeSource, edist (lineTest B a r f ω).toReal
        (retainedTest B a b C r l (jacTest f) ω).toReal ≤
      (∫⁻ x, discarded B a b r l (x,ω) ∂lineLaw) + lineRaw B a r ω (Ioc (-C) C)ᶜ := by
  filter_upwards [lineTest_finite B hr a hf hf'] with ω hω
  rw [retained_restrict B hr a b C l hf ω]
  let F := fun x => ENNReal.ofReal (fullDensity B a r (x,ω))
  let D := fun x => discarded B a b r l (x,ω)
  let G := fun x => retained B a b r l (x,ω)
  let S := Ioc (-C) C
  let Y := S.indicator (fun x => G x * f x)
  have hm : Measurable D := (discarded_meas B hr a b l).comp (measurable_id.prodMk measurable_const)
  have hn : Measurable Y := (((retained_meas B hr a b l).comp
    (measurable_id.prodMk measurable_const)).mul hf).indicator measurableSet_Ioc
  have he (x) : G x + D x = F x := retained_add B a b r l (x,ω)
  have hy : (∫⁻ x, Y x ∂lineLaw) ≤ lineTest B a r f ω := by
    refine lintegral_mono fun x => ?_
    change Y x ≤ F x * f x
    unfold Y
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx,← he x]
      exact mul_le_mul' (le_add_right le_rfl) le_rfl
    · rw [indicator_of_notMem hx]; exact zero_le _
  have ht := (hy.trans_lt (lt_top_iff_ne_top.mpr hω)).ne
  rw [edist_dist,Real.dist_eq,abs_of_nonneg
    (sub_nonneg.mpr ((ENNReal.toReal_le_toReal ht hω).mpr hy)),
    ← ENNReal.toReal_sub_of_le hy hω,ENNReal.ofReal_toReal
      (ne_of_lt (lt_of_le_of_lt tsub_le_self (lt_top_iff_ne_top.mpr hω)))]
  apply tsub_le_iff_right.mpr
  rw [lineRaw,withDensity_apply _ measurableSet_Ioc.compl,← lintegral_indicator measurableSet_Ioc.compl]
  change lineTest B a r f ω ≤ ((∫⁻ x, D x ∂lineLaw) + ∫⁻ x, Sᶜ.indicator F x ∂lineLaw) +
    ∫⁻ x, Y x ∂lineLaw
  rw [← lintegral_add_left hm,← lintegral_add_right _ hn]
  apply lintegral_mono
  intro x
  change F x * f x ≤ D x + Sᶜ.indicator F x + Y x
  by_cases hx : x ∈ S
  · simp only [Y,indicator_of_mem hx,indicator_of_notMem (show x ∉ Sᶜ from not_not.mpr hx),
      add_zero,← he x,add_mul,add_comm (G x * f x)]
    exact add_le_add (mul_le_of_le_one_right' (hf' x)) le_rfl
  · rw [indicator_of_mem (show x ∈ Sᶜ from hx)]
    exact (mul_le_of_le_one_right' (hf' x)).trans ((le_add_left le_rfl).trans (le_add_right le_rfl))

end DiskDet.Semicircle
end
