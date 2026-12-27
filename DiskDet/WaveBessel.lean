import DiskDet.PoleNormalize
import Mathlib.Analysis.Meromorphic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import DiskDet.DiskAnomaly
import Mathlib.Analysis.Distribution.FourierSchwartz
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! ## PoleRemainder -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open Asymptotics
variable {s : ℂ} {f : ℝ → ℝ} {δ : ℝ}
variable (A B C : ℂ)

theorem singular_local : LocallyIntegrableOn (singularTerms A B C) (Ioi 0) := by
  rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
  intro K hK hk
  have hi (c a : ℂ) : IntegrableOn (fun t => c * cutPower a t) K := by
    have hc : ContinuousOn (fun t : ℝ => (t:ℂ)^a) K := by
      intro t ht
      have hsl : (t:ℂ) ∈ Complex.slitPlane := by
        simp [Complex.mem_slitPlane_iff,show 0 < t from hK ht]
      exact (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const hsl).continuousWithinAt
    exact ((hc.integrableOn_compact (μ := volume) hk).indicator measurableSet_Ioc).const_mul c
  exact ((hi A _).add (hi B _)).add (hi C _)

theorem subtracted_local (hc : ContinuousOn f (Ioi 0)) :
    LocallyIntegrableOn (subtracted A B C f) (Ioi 0) :=
  (Complex.continuous_ofReal.comp_continuousOn hc).locallyIntegrableOn
    measurableSet_Ioi |>.sub (singular_local A B C)

theorem subtracted_large {a K : ℝ} (hf : ∀ t : ℝ, 1 ≤ t → ‖f t‖ ≤ K * Real.exp (-t*a)) :
    subtracted A B C f =O[atTop] fun t => Real.exp (-a*t) := by
  apply (beyond_decay hf 1).congr' _ (EventuallyEq.refl _ _)
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  have hn : t ∉ Ioc (0:ℝ) 1 := fun h => ht.not_ge h.2
  simp only [beyond,indicator_of_mem (show t ∈ Ioi 1 from ht),
    subtracted,liftTime,singularTerms,cutPower,indicator_of_notMem hn,mul_zero,add_zero,sub_zero]

def remainderEstimate (f : ℝ → ℝ) (δ : ℝ) : Prop :=
  subtracted A B C f =O[𝓝[>] 0] (fun t : ℝ => t ^ δ)

theorem remainder_analytic {a K : ℝ} (ha : 0 < a)
    (hc : ContinuousOn f (Ioi 0)) (hf : ∀ t : ℝ, 1 ≤ t → ‖f t‖ ≤ K * Real.exp (-t*a))
    (hr : remainderEstimate A B C f δ) (hs : -δ < s.re) :
    AnalyticAt ℂ (_root_.mellin (subtracted A B C f)) s := by
  have hu : IsOpen {z : ℂ | -δ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  apply DifferentiableOn.analyticAt _ (hu.mem_nhds hs)
  intro z hz
  exact (mellin_differentiableAt_of_isBigO_rpow_exp (b := -δ) ha
    (subtracted_local A B C hc) (subtracted_large A B C hf)
    (by rw [neg_neg]; exact hr) hz).differentiableWithinAt

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PoleExtension -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open Asymptotics
variable {s : ℂ} {f : ℝ → ℝ} {δ : ℝ}
variable (A B C : ℂ)

theorem reciprocal_analytic (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => (Complex.Gamma z)⁻¹) s :=
  Complex.differentiable_one_div_Gamma.analyticAt s

theorem shifted_analytic (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => (Complex.Gamma (z+1))⁻¹) s :=
  (Complex.differentiable_one_div_Gamma.comp (differentiable_id.add_const 1)).analyticAt s

theorem regularized_meromorphic
    (h : AnalyticAt ℂ (_root_.mellin (subtracted A B C f)) s) :
    MeromorphicAt (regularized A B C f) s := by
  have hp (a b : ℂ) : MeromorphicAt (fun z => a / (z-b)) s :=
    (MeromorphicAt.const a s).fun_div ((MeromorphicAt.id s).sub (.const b s))
  exact (((h.meromorphicAt.fun_add (hp A 1)).fun_add (hp B (1/2))).fun_mul
    (reciprocal_analytic s).meromorphicAt).fun_add
      ((MeromorphicAt.const C s).fun_mul (shifted_analytic s).meromorphicAt)

theorem finitePart_analytic
    (h : AnalyticAt ℂ (_root_.mellin (subtracted A B C f)) s)
    (h₁ : s ≠ 1) (h₂ : s ≠ 1/2) : AnalyticAt ℂ (finitePart A B C f) s := by
  have hp (a b : ℂ) (hb : s ≠ b) : AnalyticAt ℂ (fun z => a / (z-b)) s :=
    analyticAt_const.fun_div (analyticAt_id.fun_sub analyticAt_const) (sub_ne_zero.mpr hb)
  exact (h.fun_add (hp A 1 h₁)).fun_add (hp B (1/2) h₂)

theorem regularized_analytic
    (h : AnalyticAt ℂ (_root_.mellin (subtracted A B C f)) s)
    (h₁ : s ≠ 1) (h₂ : s ≠ 1/2) : AnalyticAt ℂ (regularized A B C f) s :=
  ((finitePart_analytic A B C h h₁ h₂).fun_mul (reciprocal_analytic s)).fun_add
    (analyticAt_const.fun_mul (shifted_analytic s))

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PoleIdentity -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open Asymptotics
variable {s : ℂ} {f : ℝ → ℝ} {δ : ℝ}
variable (A B C : ℂ)

theorem meromorphic_germ {U : Set ℂ} (hu : IsPreconnected U) {F G : ℂ → ℂ}
    (hf : MeromorphicOn F U) (hg : MeromorphicOn G U)
    {x y : ℂ} (hx : x ∈ U) (hy : y ∈ U) (he : F =ᶠ[𝓝[≠] x] G) :
    F =ᶠ[𝓝[≠] y] G := by
  let S := {z : ℂ | ∀ᶠ w in 𝓝[≠] z, F w = G w}
  let T := {z : ℂ | ∀ᶠ w in 𝓝[≠] z, F w ≠ G w}
  have hc : U ⊆ S ∪ T := by
    intro z hz
    by_cases h : ∃ᶠ w in 𝓝[≠] z, F w = G w
    · exact Or.inl (((hf z hz).frequently_eq_iff_eventuallyEq (hg z hz)).mp h)
    · exact Or.inr (not_frequently.mp h)
  rcases hc hy with h|h
  · exact h
  obtain ⟨z,_,hs,ht⟩ := hu S T isOpen_setOf_eventually_nhdsWithin
    isOpen_setOf_eventually_nhdsWithin hc ⟨x,hx,he⟩ ⟨y,hy,h⟩
  have hh : F =ᶠ[𝓝[≠] z] G := hs
  exact False.elim (hh.frequently ht)

theorem continuation_unique {F G : ℂ → ℂ} (hd : 0 < δ)
    (hf : MeromorphicOn F {z : ℂ | -δ < z.re})
    (hg : MeromorphicOn G {z : ℂ | -δ < z.re})
    (h₁ : ContinuousAt F 0) (h₂ : ContinuousAt G 0)
    (he : ∀ z : ℂ, 1 < z.re → F z = G z) :
    F =ᶠ[𝓝 0] G := by
  have h : F =ᶠ[𝓝 (2:ℂ)] G := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2:ℂ) ∈ {z : ℂ | 1 < z.re} by norm_num)] with z hz
    exact he z hz
  have hn := meromorphic_germ (convex_halfSpace_re_gt (-δ)).isPreconnected hf hg
    (x := 2) (y := 0) (by simp; linarith) (by simp [hd]) (h.filter_mono nhdsWithin_le_nhds)
  have hv : F 0 = G 0 := tendsto_nhds_unique (h₁.continuousWithinAt.tendsto.congr' hn)
    h₂.continuousWithinAt.tendsto
  rw [EventuallyEq, eventually_nhdsWithin_iff] at hn
  filter_upwards [hn] with z hz
  rcases eq_or_ne z 0 with rfl|h'
  · exact hv
  exact hz h'

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PoleGerm -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open Asymptotics
variable {s : ℂ} {f : ℝ → ℝ} {δ : ℝ}
variable (A B C : ℂ)

/-- Meromorphic continuation from the absolutely convergent half-plane
to a larger half-plane containing zero, with regularity at zero. -/
structure Continues (Z F : ℂ → ℂ) (δ : ℝ) : Prop where
  width : 0 < δ
  agrees : ∀ z : ℂ, 1 < z.re → F z = Z z
  domain : MeromorphicOn F {z : ℂ | -δ < z.re}
  regular : AnalyticAt ℂ F 0

theorem Continues.germ {Z F G : ℂ → ℂ} {η : ℝ}
    (hf : Continues Z F δ) (hg : Continues Z G η) : F =ᶠ[𝓝 0] G := by
  refine continuation_unique (lt_min hf.width hg.width) ?_ ?_
    hf.regular.continuousAt hg.regular.continuousAt
    (fun z hz => (hf.agrees z hz).trans (hg.agrees z hz).symm)
  · intro z hz
    change -min δ η < z.re at hz
    exact hf.domain z (lt_of_le_of_lt (neg_le_neg (min_le_left δ η)) hz)
  · intro z hz
    change -min δ η < z.re at hz
    exact hg.domain z (lt_of_le_of_lt (neg_le_neg (min_le_right δ η)) hz)

theorem Continues.derivative {Z F G : ℂ → ℂ} {η : ℝ}
    (hf : Continues Z F δ) (hg : Continues Z G η) : deriv F 0 = deriv G 0 :=
  (hf.germ hg).deriv_eq

theorem regularized_continues {Z : ℂ → ℂ} {a K : ℝ}
    (hd : 0 < δ) (ha : 0 < a) (hc : ContinuousOn f (Ioi 0))
    (hf : ∀ t : ℝ, 1 ≤ t → ‖f t‖ ≤ K * Real.exp (-t*a))
    (hm : ∀ s : ℂ, 1 < s.re → HasMellin (liftTime f) s (Z s * Complex.Gamma s))
    (hr : remainderEstimate A B C f δ) :
    Continues Z (regularized A B C f) δ := by
  refine ⟨hd,fun z hz => regularized_agrees A B C hz (hm z hz),?_,?_⟩
  · intro z hz
    exact regularized_meromorphic A B C (remainder_analytic A B C ha hc hf hr hz)
  · exact regularized_analytic A B C
      (remainder_analytic A B C ha hc hf hr (by simp [hd])) (by norm_num) (by norm_num)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PoleDisk -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open Asymptotics
variable {s : ℂ} {f : ℝ → ℝ} {δ : ℝ}
variable (A B C : ℂ)

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {q : ℂ → ℝ} (hq : ContinuousOn q (closedBall 0 1))

include hσ in
theorem heat_continues (hd : 0 < δ)
    (hr : remainderEstimate A B C (heat σ) δ) :
    Continues (zeta σ) (regularized A B C (heat σ)) δ := by
  obtain ⟨K,_,hb⟩ := heat_large hσ
  refine regularized_continues A B C (K := K) hd (minMax_pos hσ 0)
    (fun _ ht => (heat_derivative hσ ht).1.continuousAt.continuousWithinAt)
    (fun t ht => ?_) (fun _ hs => heat_mellin hσ hs) hr
  rw [Real.norm_eq_abs,abs_of_pos (heat_positive hσ (zero_lt_one.trans_le ht))]
  exact hb t ht

theorem path_continues (hd : 0 < δ)
    (hr : remainderEstimate A B C (averageHeat hσ hq) δ) :
    Continues (pathZeta hσ hq) (regularized A B C (averageHeat hσ hq)) δ := by
  obtain ⟨_,_,ha,_,h⟩ := average_decay hσ hq
  exact regularized_continues A B C hd ha (average_continuous hσ hq) h
    (fun _ hs => average_mellin hσ hq hs) hr

def relativeExtension (f : ℝ → ℝ) (z : ℂ) := 2*z * regularized A B C f z

theorem difference_continues (hd : 0 < δ)
    (hr : remainderEstimate A B C (averageHeat hσ hq) δ) :
    Continues (fun z => zeta (line σ q 1) z - zeta σ z)
      (relativeExtension A B C (averageHeat hσ hq)) δ := by
  have h := path_continues A B C hσ hq hd hr
  refine ⟨hd,fun z hz => ?_,fun z hz => ?_,?_⟩
  · rw [relativeExtension,h.agrees z hz,path_formula hσ hq hz]
  · exact ((MeromorphicAt.const 2 z).fun_mul (.id z)).fun_mul (h.domain z hz)
  · exact (analyticAt_const.fun_mul analyticAt_id).fun_mul h.regular

theorem relative_derivative (hd : 0 < δ)
    (hr : remainderEstimate A B C (averageHeat hσ hq) δ) :
    HasDerivAt (relativeExtension A B C (averageHeat hσ hq)) (2*C) 0 := by
  have h := path_continues A B C hσ hq hd hr
  simpa only [relativeExtension,mul_one,mul_zero,zero_mul,add_zero,regularized_value] using
    (((hasDerivAt_id' (0:ℂ)).const_mul 2).mul h.regular.differentiableAt.hasDerivAt)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PoleDifference -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open Asymptotics
variable {s : ℂ} {f : ℝ → ℝ} {δ : ℝ}
variable (A B C : ℂ)

variable {Z W F G : ℂ → ℂ} {η : ℝ}

theorem Continues.difference (hf : Continues Z F δ) (hg : Continues W G η) :
    Continues (fun z => Z z - W z) (fun z => F z - G z) (min δ η) := by
  refine ⟨lt_min hf.width hg.width,fun z hz => by rw [hf.agrees z hz,hg.agrees z hz],
    ?_,hf.regular.fun_sub hg.regular⟩
  intro z hz
  change -min δ η < z.re at hz
  exact (hf.domain z (lt_of_le_of_lt (neg_le_neg (min_le_left δ η)) hz)).sub
    (hg.domain z (lt_of_le_of_lt (neg_le_neg (min_le_right δ η)) hz))

theorem Continues.recover (hf : Continues Z F δ)
    (hg : Continues (fun z => W z - Z z) G η) :
    Continues W (fun z => F z + G z) (min δ η) := by
  refine ⟨lt_min hf.width hg.width,fun z hz => ?_,?_,hf.regular.fun_add hg.regular⟩
  · rw [hf.agrees z hz,hg.agrees z hz]; ring
  intro z hz
  change -min δ η < z.re at hz
  exact (hf.domain z (lt_of_le_of_lt (neg_le_neg (min_le_left δ η)) hz)).add
    (hg.domain z (lt_of_le_of_lt (neg_le_neg (min_le_right δ η)) hz))


open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {q : ℂ → ℝ} (hq : ContinuousOn q (closedBall 0 1))


theorem spectral_difference {α β : ℝ} (hd : 0 < δ)
    (hr : remainderEstimate A B C (averageHeat hσ hq) δ)
    (hf : Continues (zeta σ) F α) (hg : Continues (zeta (line σ q 1)) G β) :
    deriv G 0 - deriv F 0 = 2*C := by
  have h := (hg.difference hf).derivative (difference_continues A B C hσ hq hd hr)
  rw [deriv_fun_sub hg.regular.differentiableAt hf.regular.differentiableAt,
    (relative_derivative A B C hσ hq hd hr).deriv] at h
  exact h

theorem spectral_existence (hd : 0 < δ)
    (hr : remainderEstimate A B C (averageHeat hσ hq) δ)
    (hf : Continues (zeta σ) F η) :
    ∃ G, Continues (zeta (line σ q 1)) G (min η δ) ∧ deriv G 0 - deriv F 0 = 2*C := by
  have h := hf.recover (W := zeta (line σ q 1)) (difference_continues A B C hσ hq hd hr)
  exact ⟨_,h,spectral_difference A B C hσ hq hd hr hf h⟩

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## CoefficientReal -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open Asymptotics
variable {f : ℝ → ℝ} {δ a b c : ℝ}

def hasExpansion (f : ℝ → ℝ) (a b c δ : ℝ) : Prop :=
  (fun t : ℝ => f t - (a/t + b/Real.sqrt t + c)) =O[𝓝[>] 0] (fun t => t^δ)

theorem singular_real {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    singularTerms a b c t = ((a/t + b/Real.sqrt t + c : ℝ) : ℂ) := by
  simp only [singularTerms,cutPower,indicator_of_mem ht,Complex.cpow_zero,mul_one,
    Complex.cpow_neg,Complex.cpow_one,Complex.ofReal_add,Complex.ofReal_div,
    Real.sqrt_eq_rpow,Complex.ofReal_cpow ht.1.le,Complex.ofReal_one,
    Complex.ofReal_ofNat]
  simp only [div_eq_mul_inv]

theorem hasExpansion.estimate (h : hasExpansion f a b c δ) :
    remainderEstimate a b c f δ := by
  obtain ⟨K,hK⟩ := isBigO_iff.mp h
  apply IsBigO.of_bound K
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    hK] with t ht ht' hb
  rw [subtracted,liftTime,singular_real ⟨ht,ht'.le⟩,← Complex.ofReal_sub,Complex.norm_real]
  exact hb

theorem hasExpansion.unique_constant {d : ℝ} (hd : 0 < δ)
    (h : hasExpansion f a b c δ) (h' : hasExpansion f a b d δ) : c = d := by
  have ht : Tendsto (fun t : ℝ => t^δ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hd.ne'] using
      (Real.continuous_rpow_const hd.le).continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  unfold hasExpansion at h h'
  have he : Tendsto (fun _ : ℝ => d-c) (𝓝[>] 0) (𝓝 0) := by
    apply ((h.sub h').trans_tendsto ht).congr'
    filter_upwards with t
    ring
  exact (sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds he)).symm

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## CoefficientDerivative -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open Asymptotics
variable {f : ℝ → ℝ} {δ a b c : ℝ}

theorem gamma_shift_deriv :
    HasDerivAt (fun z : ℂ => (Complex.Gamma (z+1))⁻¹)
      (Real.eulerMascheroniConstant : ℂ) 0 := by
  have h : HasDerivAt Complex.Gamma (-(Real.eulerMascheroniConstant:ℂ)) (0+1) := by
    rw [zero_add]; exact Complex.hasDerivAt_Gamma_one
  have hh := h.comp (0:ℂ) ((hasDerivAt_id' (0:ℂ)).add_const 1)
  have hn : Complex.Gamma ((0:ℂ)+1) ≠ 0 := by simp [Complex.Gamma_one]
  simpa [Function.comp_def,Complex.Gamma_one] using hh.inv hn

theorem regularized_derivative {A B C : ℂ}
    (h : AnalyticAt ℂ (_root_.mellin (subtracted A B C f)) 0) :
    HasDerivAt (regularized A B C f)
      (_root_.mellin (subtracted A B C f) 0 - A - 2*B + C * Real.eulerMascheroniConstant) 0 := by
  have hc := finitePart_analytic A B C h (by norm_num) (by norm_num)
  have he := (hc.differentiableAt.hasDerivAt.mul reciprocal_at_zero).add
    (gamma_shift_deriv.const_mul C)
  simp only [Complex.Gamma_zero,inv_zero,mul_zero,mul_one,zero_add] at he
  convert he using 1
  unfold finitePart
  ring

def realRemainder (f : ℝ → ℝ) (a b c t : ℝ) :=
  f t - (Ioc 0 1).indicator (fun u => a/u + b/Real.sqrt u + c) t

theorem remainder_real (t : ℝ) :
    subtracted a b c f t = (realRemainder f a b c t : ℂ) := by
  rw [subtracted,liftTime,realRemainder,Complex.ofReal_sub]
  by_cases h : t ∈ Ioc (0:ℝ) 1
  · rw [singular_real h,indicator_of_mem h]
  · simp only [singularTerms,cutPower,indicator_of_notMem h,mul_zero,add_zero,Complex.ofReal_zero]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## CoefficientIntegral -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open Asymptotics
variable {f : ℝ → ℝ} {δ a b c : ℝ}

theorem zero_mellin_real :
    _root_.mellin (subtracted a b c f) 0 =
      ((∫ t in Ioi (0:ℝ), realRemainder f a b c t / t : ℝ) : ℂ) := by
  rw [_root_.mellin,← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only
  rw [zero_sub,Complex.cpow_neg,Complex.cpow_one,smul_eq_mul,remainder_real,
    Complex.ofReal_div,div_eq_mul_inv,mul_comm]

def logFinitePart (f : ℝ → ℝ) (a b c : ℝ) :=
  a + 2*b - c * Real.eulerMascheroniConstant -
    ∫ t in Ioi (0:ℝ), realRemainder f a b c t / t

theorem logFinitePart_derivative
    (h : AnalyticAt ℂ (_root_.mellin (subtracted a b c f)) 0) :
    deriv (regularized a b c f) 0 = -(logFinitePart f a b c : ℂ) := by
  rw [(regularized_derivative h).deriv,zero_mellin_real,logFinitePart]
  push_cast
  ring

theorem logFinitePart_integrable {k K : ℝ} (hk : 0 < k) (hd : 0 < δ)
    (hc : ContinuousOn f (Ioi 0)) (hf : ∀ t : ℝ, 1 ≤ t → ‖f t‖ ≤ K * Real.exp (-t*k))
    (hr : hasExpansion f a b c δ) :
    IntegrableOn (fun t => realRemainder f a b c t / t) (Ioi 0) := by
  have h := mellinConvergent_of_isBigO_rpow_exp (s := 0) (b := -δ) hk
    (subtracted_local a b c hc) (subtracted_large a b c hf)
    (by rw [neg_neg]; exact hr.estimate) (by simp [hd])
  have hi : IntegrableOn (fun t => ((realRemainder f a b c t / t : ℝ) : ℂ)) (Ioi 0) := by
    apply Integrable.congr h
    filter_upwards with t
    rw [zero_sub,Complex.cpow_neg,Complex.cpow_one,smul_eq_mul,remainder_real,
      Complex.ofReal_div,div_eq_mul_inv,mul_comm]
  exact hi.re

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## CoefficientDeterminant -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open Asymptotics
variable {f : ℝ → ℝ} {δ a b c : ℝ}

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {q : ℂ → ℝ} (hq : ContinuousOn q (closedBall 0 1))


/-- A positive number whose real logarithm is the negative complex derivative
at zero of a continuation of the disk Dirichlet spectral series. -/
def IsDeterminant (σ : ℂ → ℝ) (d : ℝ) : Prop :=
  0 < d ∧ ∃ (F : ℂ → ℂ) (η : ℝ), Continues (zeta σ) F η ∧
    deriv F 0 = -(Real.log d : ℂ)

theorem IsDeterminant.unique {d e : ℝ} (hd : IsDeterminant σ d) (he : IsDeterminant σ e) :
    d = e := by
  obtain ⟨hd,_,_,hf,h⟩ := hd
  obtain ⟨he,_,_,hg,h'⟩ := he
  have hu := hf.derivative hg
  rw [h,h',neg_inj,Complex.ofReal_inj] at hu
  exact Real.log_injOn_pos hd he hu

include hσ in
theorem determinant_from_heat (hd : 0 < δ) (hr : hasExpansion (heat σ) a b c δ) :
    IsDeterminant σ (Real.exp (logFinitePart (heat σ) a b c)) := by
  obtain ⟨K,_,h⟩ := heat_large hσ
  refine ⟨Real.exp_pos _,_,_,heat_continues a b c hσ hd hr.estimate,?_⟩
  rw [Real.log_exp]
  apply logFinitePart_derivative
  refine remainder_analytic a b c (K := K) (minMax_pos hσ 0)
    (fun _ ht => (heat_derivative hσ ht).1.continuousAt.continuousWithinAt)
    (fun t ht => ?_) hr.estimate (by simp [hd])
  rw [Real.norm_eq_abs,abs_of_pos (heat_positive hσ (zero_lt_one.trans_le ht))]
  exact h t ht

theorem determinant_from_path {d : ℝ} (hd : 0 < δ)
    (hr : hasExpansion (averageHeat hσ hq) a b c δ) (h : IsDeterminant σ d) :
    IsDeterminant (line σ q 1) (d * Real.exp (-2*c)) := by
  obtain ⟨hp,_,_,hf,he⟩ := h
  obtain ⟨G,hg,hu⟩ := spectral_existence a b c hσ hq hd hr.estimate hf
  refine ⟨mul_pos hp (Real.exp_pos _),G,_,hg,?_⟩
  rw [sub_eq_iff_eq_add.mp hu,he,Real.log_mul hp.ne' (Real.exp_pos _).ne',Real.log_exp]
  push_cast
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## CoefficientDisk -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open Asymptotics
variable {f : ℝ → ℝ} {δ a b c : ℝ}

open scoped ContDiff
variable {q : ℂ → ℝ} (hq : ContinuousOn q (closedBall 0 1))

def diskArea (q : ℂ → ℝ) := ∫ z in D, Real.exp (2*q z)
def diskLength (q : ℂ → ℝ) := 2*Real.pi * boundaryMean (fun z => Real.exp (q z))

def areaChange (q : ℂ → ℝ) := (diskArea q - Real.pi) / (8 * Real.pi)
def lengthChange (q : ℂ → ℝ) := -(diskLength q - 2*Real.pi) / (8 * Real.sqrt Real.pi)
def constantTerm (q : ℂ → ℝ) := dirichlet q / 12 + boundaryMean q / 6

def diskAverage := averageHeat (σ := fun _ => 0) continuousOn_const hq

def IsRelativeDeterminant (q : ℂ → ℝ) (R : ℝ) : Prop :=
  ∃ d e, IsDeterminant (fun _ => 0) d ∧ IsDeterminant q e ∧ R = e/d

theorem IsRelativeDeterminant.unique {R S : ℝ}
    (h : IsRelativeDeterminant q R) (h' : IsRelativeDeterminant q S) : R = S := by
  obtain ⟨_,_,hd,he,rfl⟩ := h
  obtain ⟨_,_,hd',he',rfl⟩ := h'
  rw [hd.unique hd',he.unique he']

theorem relative_from_average {d : ℝ} (hd : IsDeterminant (fun _ => 0) d)
    (hδ : 0 < δ) (hr : hasExpansion (diskAverage hq) a b c δ) :
    IsRelativeDeterminant q (Real.exp (-2*c)) := by
  have h := determinant_from_path (σ := fun _ => 0) continuousOn_const hq hδ hr hd
  rw [show line (fun _ => 0) q 1 = q by funext z; simp [line]] at h
  exact ⟨d,_,hd,h,(mul_div_cancel_left₀ _ hd.1.ne').symm⟩

theorem spectral_energy {d : ℝ} (hd : IsDeterminant (fun _ => 0) d)
    (hδ : 0 < δ)
    (hr : hasExpansion (diskAverage hq) a b (constantTerm q) δ) :
    IsRelativeDeterminant q (energyDet q) := by
  rw [energyDet,show -dirichlet q / 6 - boundaryMean q / 3 = -2*constantTerm q by
    unfold constantTerm; ring]
  exact relative_from_average hq hd hδ hr

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## CoefficientAnomaly -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open Asymptotics
variable {f : ℝ → ℝ} {δ a b c : ℝ}

open scoped ContDiff
variable {q : ℂ → ℝ} (hq : ContinuousOn q (closedBall 0 1))

/-- The only two analytic estimates in this implication concern the
unweighted Euclidean disk and the integrated local heat trace. -/
theorem anomaly_from_expansions
    (hflat : hasExpansion (heat (fun _ => 0)) (1/4) (-Real.sqrt Real.pi/4) (1/6) (1/2))
    (hr : hasExpansion (diskAverage hq)
      (areaChange q) (lengthChange q) (constantTerm q) (1/2)) :
    ∃! R, IsRelativeDeterminant q R := by
  have hd := determinant_from_heat (σ := fun _ => 0) continuousOn_const (by norm_num) hflat
  have h := spectral_energy hq hd (by norm_num) hr
  exact ⟨_,h,fun _ h' => h'.unique h⟩

theorem spectral_ratio_iff
    (hflat : hasExpansion (heat (fun _ => 0)) (1/4) (-Real.sqrt Real.pi/4) (1/6) (1/2))
    (hr : hasExpansion (diskAverage hq)
      (areaChange q) (lengthChange q) (constantTerm q) (1/2))
    (R : ℝ) :
    IsRelativeDeterminant q R ↔
      0 < R ∧ Real.log R = -dirichlet q / 6 - boundaryMean q / 3 := by
  have hd := determinant_from_heat (σ := fun _ => 0) continuousOn_const (by norm_num) hflat
  have h := spectral_energy hq hd (by norm_num) hr
  constructor
  · intro h'
    rw [h'.unique h,energyDet,Real.log_exp]
    exact ⟨Real.exp_pos _,rfl⟩
  · rintro ⟨hp,he⟩
    rw [← Real.exp_log hp,he]
    exact h

theorem anomaly_for_spectral_function (det : (ℂ → ℝ) → ℝ)
    (hd : ∀ q : ℂ → ℝ, ContDiff ℝ ∞ q → fluxMean q = 0 → IsRelativeDeterminant q (det q))
    (hflat : hasExpansion (heat (fun _ => 0)) (1/4) (-Real.sqrt Real.pi/4) (1/6) (1/2))
    (hr : ∀ (q : ℂ → ℝ) (hs : ContDiff ℝ ∞ q), fluxMean q = 0 →
      hasExpansion (diskAverage hs.continuous.continuousOn)
        (areaChange q) (lengthChange q) (constantTerm q) (1/2)) :
    PolyakovAlvarez det := by
  intro q hs hf
  obtain ⟨hp,he⟩ := (spectral_ratio_iff hs.continuous.continuousOn
    hflat (hr q hs hf) _).mp (hd q hs hf)
  refine ⟨hp,he.trans ?_⟩
  rw [dirichlet]
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## WaveFourier -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

def liftPlane (u : ℂ → ℝ) (z : ℂ) := (u z : ℂ)

theorem wave_conjugate (u : ℂ → ℝ) (w : ℂ) :
    conj (𝓕 (liftPlane u) w) = 𝓕⁻ (liftPlane u) w := by
  rw [Real.fourierIntegral_eq',Real.fourierIntegralInv_eq',← integral_conj]
  apply integral_congr_ae
  filter_upwards with z
  simp [smul_eq_mul,liftPlane,← Complex.exp_conj,map_ofNat]

theorem wave_flip {f g : ℂ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ w, 𝓕 f w * g w) = ∫ z, f z * 𝓕 g z := by
  simpa only [smul_eq_mul,Real.fourierIntegral,flip_innerₗ] using
    (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℂ)
      Real.continuous_fourierChar continuous_inner hf hg)

theorem wave_parseval {u : ℂ → ℝ} (hu : HasCompactSupport u) (hs : ContDiff ℝ ∞ u) :
    (∫ w, ‖𝓕 (liftPlane u) w‖^2) = ∫ z, (u z)^2 := by
  have hc : HasCompactSupport (liftPlane u) :=
    hu.comp_left (show (Complex.ofReal 0) = 0 by simp)
  have hd : ContDiff ℝ ∞ (liftPlane u) := Complex.ofRealCLM.contDiff.comp hs
  let f := hc.toSchwartzMap hd
  have hh : Integrable (𝓕 (liftPlane u)) := (SchwartzMap.fourierTransformCLM ℂ f).integrable
  have h : Integrable (𝓕⁻ (liftPlane u)) := by
    rw [show 𝓕⁻ (liftPlane u) = (fun t => 𝓕 (liftPlane u) (-t)) from
      funext (Real.fourierIntegralInv_eq_fourierIntegral_neg _)]
    exact hh.comp_neg
  have hi : Integrable (liftPlane u) := f.integrable
  have he := wave_flip hi h
  rw [Continuous.fourier_inversion_inv hd.continuous hi hh] at he
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,← integral_complex_ofReal]
  simp_rw [← wave_conjugate,Complex.mul_conj,Complex.normSq_eq_norm_sq] at he
  rw [he]
  simp only [liftPlane,Complex.ofReal_mul,sq]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## WaveDirection -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

def direction (u : ℂ → ℝ) (v z : ℂ) := fderiv ℝ u z v

variable {u : ℂ → ℝ}

theorem direction_smooth (hs : ContDiff ℝ ∞ u) (v : ℂ) :
    ContDiff ℝ ∞ (direction u v) :=
  (hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem direction_lift (hs : ContDiff ℝ ∞ u) (v : ℂ) :
    liftPlane (direction u v) = (fun z => fderiv ℝ (liftPlane u) z v) := by
  funext z
  have hf := (hs.differentiable (by simp) z).hasFDerivAt
  have he : fderiv ℝ (liftPlane u) z = Complex.ofRealCLM.comp (fderiv ℝ u z) :=
    (Complex.ofRealCLM.hasFDerivAt.comp z hf).fderiv
  rw [he]
  rfl

theorem wave_direction (hu : HasCompactSupport u) (hs : ContDiff ℝ ∞ u) (v w : ℂ) :
    ‖𝓕 (liftPlane (direction u v)) w‖ = 2 * Real.pi * |⟪w,v⟫_ℝ| * ‖𝓕 (liftPlane u) w‖ := by
  have hc : HasCompactSupport (liftPlane u) :=
    hu.comp_left (show (Complex.ofReal 0) = 0 by simp)
  have hd : ContDiff ℝ ∞ (liftPlane u) := Complex.ofRealCLM.contDiff.comp hs
  have hi := hd.continuous.integrable_of_hasCompactSupport (μ := volume) hc
  have hj := (hd.continuous_fderiv (by simp)).integrable_of_hasCompactSupport
    (μ := volume) (hc.fderiv ℝ)
  rw [direction_lift hs,← Real.fourierIntegral_continuousLinearMap_apply hj,
    Real.fourierIntegral_fderiv hi (hd.differentiable (by simp)) hj,
    VectorFourier.fourierSMulRight_apply,norm_smul,norm_smul]
  simp only [norm_neg,norm_mul,Complex.norm_I,mul_one,Complex.norm_of_nonneg Real.pi_pos.le,
    ContinuousLinearMap.neg_apply,Real.norm_eq_abs]
  norm_num [mul_assoc]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## WaveKinetic -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

def waveDensity (u : ℂ → ℝ) (w : ℂ) : ℝ := ‖𝓕 (liftPlane u) w‖^2

def kinetic (w : ℂ) : ℝ := (2*Real.pi)^2 * ‖w‖^2

theorem wave_integrable {u : ℂ → ℝ} (hu : HasCompactSupport u) (hs : ContDiff ℝ ∞ u) :
    Integrable (waveDensity u) := by
  have hc : HasCompactSupport (liftPlane u) :=
    hu.comp_left (show (Complex.ofReal 0) = 0 by simp)
  have hd : ContDiff ℝ ∞ (liftPlane u) := Complex.ofRealCLM.contDiff.comp hs
  let f := SchwartzMap.fourierTransformCLM ℂ (hc.toSchwartzMap hd)
  exact (memLp_two_iff_integrable_sq_norm f.continuous.aestronglyMeasurable).mp (f.memLp 2)

theorem kinetic_identity (u : Test) (w : ℂ) :
    kinetic w * waveDensity u.val w =
      waveDensity (direction u.val 1) w + waveDensity (direction u.val Complex.I) w := by
  rw [kinetic,waveDensity,waveDensity,waveDensity,
    wave_direction (compact u) (smooth u),wave_direction (compact u) (smooth u)]
  simp [mul_pow,sq_abs]
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

theorem wave_mass (u : Test) : (∫ w, waveDensity u.val w) = ‖values u‖^2 := by
  rw [← plain_identity,setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact wave_parseval (compact u) (smooth u)
  · intro z hz
    rw [image_eq_zero_of_notMem_tsupport (fun h => hz (inside u h))]
    norm_num

theorem wave_component (u : Test) (v : ℂ) :
    Integrable (waveDensity (direction u.val v)) :=
  wave_integrable ((compact u).fderiv_apply ℝ v) (direction_smooth (smooth u) v)

theorem integrable_kinetic (u : Test) :
    Integrable (fun w => kinetic w * waveDensity u.val w) := by
  simp_rw [kinetic_identity]
  exact (wave_component u 1).add (wave_component u Complex.I)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## WaveEnergy -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

theorem wave_energy (u : Test) :
    (∫ w, kinetic w * waveDensity u.val w) = energyForm u := by
  have hd (v : ℂ) : Integrable (fun z => direction u.val v z ^ 2) :=
    by
      simp only [sq]
      exact ((direction_smooth (smooth u) v).continuous.mul
        (direction_smooth (smooth u) v).continuous).integrable_of_hasCompactSupport
          ((compact u).fderiv_apply ℝ v).mul_left
  have he (v : ℂ) : (∫ w, waveDensity (direction u.val v) w) =
      ∫ z, direction u.val v z ^ 2 :=
    wave_parseval ((compact u).fderiv_apply ℝ v) (direction_smooth (smooth u) v)
  simp_rw [kinetic_identity]
  rw [integral_add (wave_component u 1) (wave_component u Complex.I),he,he,
    ← integral_add (hd 1) (hd Complex.I),energy_identity,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simp only [direction,sq]
  · intro z hz
    simp [fderiv_of_notMem_tsupport ℝ (fun h => hz (inside u h))]

def symbol (t : ℝ) (w : ℂ) := Real.exp (-t * kinetic w)

theorem symbol_nonneg (t : ℝ) (w : ℂ) : 0 ≤ symbol t w := (Real.exp_pos _).le

theorem symbol_integral {t : ℝ} (ht : 0 < t) :
    (∫ w, symbol t w) = 1/(4*Real.pi*t) := by
  have he (w : ℂ) : symbol t w = Real.exp (-(t*(2*Real.pi)^2)*‖w‖^2) := by
    rw [symbol,kinetic,← mul_assoc,neg_mul]
  simp_rw [he]
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity),Complex.finrank_real_complex]
  norm_num
  field_simp
  norm_num

theorem symbol_integrable {t : ℝ} (ht : 0 < t) : Integrable (symbol t) := by
  by_contra hn
  have he := symbol_integral ht
  rw [integral_undef hn] at he
  exact (by positivity : 0 < 1/(4*Real.pi*t)).ne he

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## WaveTangent -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

def linearWave (t r : ℝ) (u : Test) (w : ℂ) :=
  Real.exp (-t*r) * ((1+t*r)*waveDensity u.val w - t*(kinetic w*waveDensity u.val w))

def linearValue (t r : ℝ) (u : H0) :=
  Real.exp (-t*r) * ((1+t*r)*‖toL2 u‖^2 - t*(2*Real.pi*‖u‖^2))

theorem linear_le_symbol (t r : ℝ) (u : Test) (w : ℂ) :
    linearWave t r u w ≤ symbol t w * waveDensity u.val w := by
  have he := Real.add_one_le_exp (t*r-t*kinetic w)
  have h := mul_le_mul_of_nonneg_left he (Real.exp_pos (-t*r)).le
  rw [← Real.exp_add,show -t*r + (t*r-t*kinetic w) = -t*kinetic w by ring] at h
  have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ waveDensity u.val w from sq_nonneg _)
  unfold linearWave symbol
  exact le_trans (le_of_eq (by ring)) h'

theorem linear_integrable (t r : ℝ) (u : Test) : Integrable (linearWave t r u) :=
  (((wave_integrable (compact u) (smooth u)).const_mul (1+t*r)).sub
    ((integrable_kinetic u).const_mul t)).const_mul _

theorem linear_integral (t r : ℝ) (u : Test) :
    (∫ w, linearWave t r u w) = linearValue t r (into u) := by
  unfold linearWave linearValue
  rw [integral_const_mul,integral_sub
    ((wave_integrable (compact u) (smooth u)).const_mul (1+t*r))
    ((integrable_kinetic u).const_mul t),integral_const_mul,integral_const_mul,
    wave_mass,wave_energy,energyForm,toL2_into]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## WavePacket -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

def wavePhase (w z : ℂ) := Complex.exp ((↑(-2 * Real.pi * ⟪z,w⟫_ℝ) : ℂ) * Complex.I)

theorem wavePhase_cont (w : ℂ) : Continuous (wavePhase w) := by
  unfold wavePhase
  fun_prop

def packetRe (w : ℂ) : Plain := HarmonicMass.plane (fun z => (wavePhase w z).re)
  (Complex.continuous_re.comp (wavePhase_cont w))

def packetIm (w : ℂ) : Plain := HarmonicMass.plane (fun z => (wavePhase w z).im)
  (Complex.continuous_im.comp (wavePhase_cont w))

theorem packet_norm (w : ℂ) : ‖packetRe w‖^2 + ‖packetIm w‖^2 = Real.pi := by
  have hi {f : ℂ → ℝ} (hf : Continuous f) : IntegrableOn (fun z => f z ^ 2) D :=
    ((hf.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) 1)).mono_set
      ball_subset_closedBall
  erw [packetRe,packetIm,HarmonicMass.plane_norm_sq,HarmonicMass.plane_norm_sq,
    ← integral_add (hi (Complex.continuous_re.comp (wavePhase_cont w))) (hi (Complex.continuous_im.comp (wavePhase_cont w)))]
  have h (z : ℂ) : (wavePhase w z).re^2 + (wavePhase w z).im^2 = 1 := by
    rw [sq,sq,← Complex.normSq_apply,← Complex.sq_norm,wavePhase,Complex.norm_exp]
    simp
  simp only [Function.comp_apply,h]
  rw [setIntegral_const,Measure.real,D,Complex.volume_ball]
  simp

theorem packet_coefficient (u : Test) (w : ℂ) :
    waveDensity u.val w = ⟪values u,packetRe w⟫_ℝ^2 + ⟪values u,packetIm w⟫_ℝ^2 := by
  have hi : IntegrableOn (fun z => wavePhase w z * liftPlane u.val z) D :=
    (((wavePhase_cont w).mul (Complex.continuous_ofReal.comp (smooth u).continuous)).continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) 1)).mono_set ball_subset_closedBall
  have he : 𝓕 (liftPlane u.val) w = ∫ z in D, wavePhase w z * liftPlane u.val z := by
    rw [Real.fourierIntegral_eq',setIntegral_eq_integral_of_forall_compl_eq_zero]
    · rfl
    · intro z hz
      rw [liftPlane,image_eq_zero_of_notMem_tsupport (fun h => hz (inside u h)),
        Complex.ofReal_zero,mul_zero]
  have hr := integral_re hi
  have hm := integral_im hi
  simp only [RCLike.re_to_complex] at hr
  simp only [RCLike.im_to_complex] at hm
  rw [waveDensity,he,Complex.sq_norm,Complex.normSq_apply,← hr,← hm,
    packetRe,packetIm,← plane_values,HarmonicMass.plane_inner,HarmonicMass.plane_inner]
  simp only [liftPlane,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.mul_im,zero_add,sq,mul_comm]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## WaveBessel -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

def defects (x y : Plain) := ‖x-y‖ * ‖x+y‖

theorem wave_defect (x y z : Plain) :
    ⟪x,z⟫_ℝ^2 ≤ ⟪y,z⟫_ℝ^2 + defects x y * ‖z‖^2 := by
  have h := mul_le_mul (abs_real_inner_le_norm (x-y) z) (abs_real_inner_le_norm (x+y) z)
    (abs_nonneg _) (by positivity)
  rw [← abs_mul,inner_sub_left,inner_add_left] at h
  unfold defects
  linarith [le_abs_self ((⟪x,z⟫_ℝ - ⟪y,z⟫_ℝ) * (⟪x,z⟫_ℝ + ⟪y,z⟫_ℝ))]

theorem wave_bessel (u : ℕ → Test) {y : ℕ → Plain} (hy : Orthonormal ℝ y)
    (S : Finset ℕ) (w : ℂ) :
    ∑ i ∈ S, waveDensity (u i).val w ≤ (1 + ∑ i ∈ S, defects (values (u i)) (y i))*Real.pi := by
  have h (z : Plain) : ∑ i ∈ S, ⟪values (u i),z⟫_ℝ^2 ≤
      (1 + ∑ i ∈ S, defects (values (u i)) (y i))*‖z‖^2 := by
    have he := hy.sum_inner_products_le (s := S) z
    simp only [Real.norm_eq_abs,sq_abs] at he
    refine (Finset.sum_le_sum (fun i _ => wave_defect (values (u i)) (y i) z)).trans ?_
    rw [Finset.sum_add_distrib,← Finset.sum_mul,add_mul,one_mul]
    exact add_le_add he le_rfl
  simp_rw [packet_coefficient]
  rw [Finset.sum_add_distrib,← packet_norm w,mul_add]
  exact add_le_add (h _) (h _)

end DiskDet.Sobolev.DirichletHeat

end
end
