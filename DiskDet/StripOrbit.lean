import DiskDet.StripDisintegration
import DiskDet.HalfPlane

/-! # Removing the constant from the strip orbit integral

After removal of the two marks the density in c is exp(-Q c) / ℓ².
An arbitrary change of origin m in Weyl coordinates leaves the joint
field and perimeter integral unchanged if one includes Q exp(Q² m).
-/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Strip
open Sobolev ModeChange MobiusChart CriticalLocalization PerimeterDraw NearCritical
open UniformEmbedding SequenceLaw TwoCharge
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 200000

def flow (a u : ℝ) (z : Pair) : Pair :=
  (z.1 + u • localCode oneImage,dilate (multiplier (a * boundaryCharge a / 2) u) z.2)

theorem flow_meas (a : ℝ) : Measurable (fun z : Pair × ℝ => flow a z.2 z.1) := by
  have hm : Continuous (fun u => multiplier (a * boundaryCharge a / 2) u) :=
    (continuous_const.mul continuous_id).rexp.subtype_mk _
  exact (measurable_fst.fst.add (measurable_snd.smul measurable_const)).prodMk
    (dilation_cont.measurable.comp ((hm.measurable.comp measurable_snd).prodMk measurable_fst.snd))

theorem flow_add (a u v : ℝ) (z : Pair) :
    flow a u (flow a v z) = flow a (u+v) z := by
  refine Prod.ext ?_ ?_
  · simp only [flow,add_smul]
    abel
  · let s := a * boundaryCharge a / 2
    change multiplier s u • (multiplier s v • finite z.2) =
      multiplier s (u+v) • finite z.2
    rw [smul_smul,show multiplier s u * multiplier s v = multiplier s (u+v) by
      apply NNReal.eq
      change Real.exp _ * Real.exp _ = Real.exp _
      rw [mul_add,Real.exp_add]]

def seen (a : ℝ) (x : Sample) (g : Triple) (c : ℝ) : Pair :=
  viewPair target (fieldView (weyl target)) (shifted a c (stripLength x.1 a c) x) g

theorem seen_meas (a : ℝ) (x : Sample) :
    Measurable (fun z : ℝ × Triple => seen a x z.2 z.1) := by
  have hm : Measurable (fun z : ℝ × Triple => shifted a z.1 (stripLength x.1 a z.1) x) := by
    unfold shifted
    apply Measurable.prodMk
    · fun_prop
    · exact dilation_cont.measurable.comp ((show Measurable (fun z : ℝ × Triple =>
        (stripLength x.1 a z.1).toNNReal) by unfold stripLength; fun_prop).prodMk
        (measurable_const (a := asPerimeter x.2.2)))
  unfold seen
  have hv := (view_meas target (fieldView_meas (weyl_meas target))).comp (hm.prodMk measurable_snd)
  simp only [Function.comp_def,Function.uncurry] at hv
  exact hv

theorem seen_shift {a : ℝ} (ha : 0 < a) {x : Sample} (hx : 0 < x.1)
    (g : Triple) (c : ℝ) :
    seen a x g c = flow a (c / boundaryCharge a) (seen a x g 0) := by
  have hq := charge_positive ha
  refine Prod.ext ?_ ?_
  · change weyl target ((1 / boundaryCharge a) •
      (x.2.1 + c • localCode oneImage),g) =
      weyl target ((1 / boundaryCharge a) • (x.2.1 + (0:ℝ) • localCode oneImage),g)
        + (c / boundaryCharge a) • localCode oneImage
    rw [zero_smul,add_zero,smul_add,smul_smul,show 1/boundaryCharge a * c =
      c / boundaryCharge a by ring,weyl_constants]
  · let s := a * boundaryCharge a / 2
    let v := asPerimeter x.2.2
    have he : (stripLength x.1 a c).toNNReal =
        multiplier s (c / boundaryCharge a) * (stripLength x.1 a 0).toNNReal := by
      apply NNReal.eq
      rw [NNReal.coe_mul,Real.coe_toNNReal _ (strip_positive hx a c).le,
        Real.coe_toNNReal _ (strip_positive hx a 0).le]
      simp only [stripLength,mul_zero,Real.exp_zero,mul_one,multiplier,NNReal.coe_mk]
      rw [show s * (c / boundaryCharge a) = a/2*c by unfold s; field_simp, mul_comm]
    change push g target (dilate (stripLength x.1 a c).toNNReal v) =
      dilate (multiplier s (c / boundaryCharge a))
        (push g target (dilate (stripLength x.1 a 0).toNNReal v))
    rw [push_dilate,push_dilate,he]
    exact (smul_smul _ _ (finite (push g target v))).symm

def integralAt (a : ℝ) (F : Pair → ℝ≥0∞) (z : Pair) :=
  ∫⁻ u, F (flow a u z) ∂constantLaw (boundaryCharge a)

theorem integralAt_meas (a : ℝ) {F : Pair → ℝ≥0∞} (hF : Measurable F) :
    Measurable (integralAt a F) := by
  letI : SFinite (constantLaw (boundaryCharge a)) := by unfold constantLaw; infer_instance
  exact (hF.comp (flow_meas a)).lintegral_prod_right'

def base (a : ℝ) (x : Sample) (g : Triple) (m : ℝ) :=
  flow a (-m) (seen a x g 0)

def jacobian (a : ℝ) (x : Sample) (m : ℝ) :=
  ENNReal.ofReal (x.1 ^ (-(2:ℝ))) * (ENNReal.ofReal (boundaryCharge a) *
    ENNReal.ofReal (Real.exp (boundaryCharge a ^ 2 * m)))

theorem constant_change {q : ℝ} (hq : 0 < q) (m : ℝ) :
    (FullField.constantMeasure q).map (fun c => c/q + m) =
      ENNReal.ofReal q • (ENNReal.ofReal (Real.exp (q^2*m)) • constantLaw q) := by
  have h := HalfPlane.constant_affine hq (r := m) rfl 0
  simpa only [add_zero,HalfPlane.tilt,mul_zero,show 0 - q^2*(-2*m)/2 = q^2*m by ring] using h

theorem strip_density {ℓ : ℝ} (hℓ : 0 < ℓ) (a c : ℝ) :
    ENNReal.ofReal (Real.exp ((a - boundaryCharge a)*c)) *
      ENNReal.ofReal ((stripLength ℓ a c) ^ (-(2:ℝ))) =
      ENNReal.ofReal (ℓ ^ (-(2:ℝ))) * ENNReal.ofReal (Real.exp (-boundaryCharge a*c)) := by
  rw [stripLength,Real.mul_rpow hℓ.le (Real.exp_pos _).le,← Real.exp_mul,
    ENNReal.ofReal_mul (Real.rpow_pos_of_pos hℓ _).le,mul_left_comm,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  congr 3
  ring

theorem affine_test {a : ℝ} (ha : 0 < a) {x : Sample} (hx : 0 < x.1)
    (g : Triple) (m : ℝ) {F : Pair → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ c : ℝ, ENNReal.ofReal (Real.exp ((a - boundaryCharge a)*c)) *
      (ENNReal.ofReal ((stripLength x.1 a c) ^ (-(2:ℝ))) * F (seen a x g c))) =
      jacobian a x m * integralAt a F (base a x g m) := by
  let q := boundaryCharge a
  let T : ℝ → ℝ := fun c => c/q + m
  let f : ℝ → ℝ≥0∞ := fun u => F (flow a u (base a x g m))
  have ht : Measurable T := by unfold T; fun_prop
  have hf : Measurable f := by
    have hf' := (hF.comp (flow_meas a)).comp
      (show Measurable (Prod.mk (base a x g m) : ℝ → Pair × ℝ) from measurable_prodMk_left)
    simp only [Function.comp_def] at hf'
    exact hf'
  have he (c : ℝ) : F (seen a x g c) = f (T c) := by
    unfold f T base q
    rw [flow_add,add_neg_cancel_right,seen_shift ha hx g c]
  have hh : (∫⁻ c, f (T c) ∂FullField.constantMeasure q) =
      ENNReal.ofReal q * (ENNReal.ofReal (Real.exp (q^2*m)) * integralAt a F (base a x g m)) := by
    rw [← lintegral_map hf ht]
    have hc := constant_change (charge_positive ha) m
    unfold T q
    rw [hc,lintegral_smul_measure,lintegral_smul_measure]
    rfl
  have hw : Measurable (fun c : ℝ => ENNReal.ofReal (Real.exp (-q * c))) := by fun_prop
  have hft : Measurable (fun c => f (T c)) := hf.comp ht
  rw [FullField.constantMeasure,lintegral_withDensity_eq_lintegral_mul _ hw hft] at hh
  have hh' : (∫⁻ c : ℝ, ENNReal.ofReal (Real.exp (-q*c)) * f (T c)) =
      ENNReal.ofReal q * (ENNReal.ofReal (Real.exp (q^2*m)) * integralAt a F (base a x g m)) := hh
  unfold q at hh'
  rw [jacobian,mul_assoc,mul_assoc,← hh']
  have hw' : Measurable (fun c => ENNReal.ofReal (Real.exp (-q*c)) * f (T c)) :=
    hw.mul hft
  unfold q at hw'
  rw [← lintegral_const_mul _ hw']
  apply lintegral_congr
  intro c
  rw [← mul_assoc,strip_density hx,he,mul_assoc]

def centeredIntegral (a : ℝ) (P : ProbabilityMeasure Sample) (m : Sample → Triple → ℝ)
    (F : Pair → ℝ≥0∞) :=
  ∫⁻ x, ∫⁻ g, jacobian a x (m x g) * F (base a x g (m x g)) ∂imageHaar target ∂P.toMeasure

theorem remove_constant {a : ℝ} (ha : 0 < a) {P : ProbabilityMeasure Sample}
    (hp : ∀ᵐ x ∂P.toMeasure, 0 < x.1) (m : Sample → Triple → ℝ)
    {F : Pair → ℝ≥0∞} (hF : Measurable F) :
    rawIntegral a P (orbitTest target F) = centeredIntegral a P m (integralAt a F) := by
  apply lintegral_congr_ae
  filter_upwards [hp] with x hx
  let f := fun z : ℝ × Triple => ENNReal.ofReal (Real.exp ((a - boundaryCharge a)*z.1)) *
      (ENNReal.ofReal ((stripLength x.1 a z.1) ^ (-(2:ℝ))) * F (seen a x z.2 z.1))
  have hf : Measurable f := by
    exact Measurable.mul (by fun_prop)
      (Measurable.mul (by unfold stripLength; fun_prop) (hF.comp (seen_meas a x)))
  calc
    _ = ∫⁻ c, ∫⁻ g, f (c,g) ∂imageHaar target ∂volume := by
      apply lintegral_congr
      intro c
      have hs := (hF.comp (seen_meas a x)).comp
        (show Measurable (Prod.mk c : Triple → ℝ × Triple) from measurable_prodMk_left)
      simp only [Function.comp_def] at hs
      dsimp only [f]
      have hl : Measurable (fun g => ENNReal.ofReal ((stripLength x.1 a c) ^ (-(2:ℝ))) *
          F (seen a x g c)) := measurable_const.mul hs
      rw [lintegral_const_mul _ hl,lintegral_const_mul _ hs]
      rfl
    _ = ∫⁻ g, ∫⁻ c, f (c,g) ∂volume ∂imageHaar target :=
      lintegral_lintegral_swap hf.aemeasurable
    _ = _ := lintegral_congr fun g => affine_test ha hx g (m x g) hF

end DiskDet.TripleAction.Strip
