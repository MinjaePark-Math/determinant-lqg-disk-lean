import DiskDet.MellinUniform
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! ## MellinPath -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {q : ℂ → ℝ} (hq : ContinuousOn q (closedBall 0 1))

variable {s : ℂ}

def pathZeta (s : ℂ) := ∫ r in (0:ℝ)..1, localZeta (line_cont hσ hq r) q s

theorem zeta_rate_interval (hs : 1 < s.re) :
    IntervalIntegrable (fun r => 2*s * localZeta (line_cont hσ hq r) q s) volume 0 1 := by
  obtain ⟨M,hM,hb⟩ := probe_bounded hq
  let C := ‖2*s‖ * ∑' i, ‖term (shift σ M) i s‖ * M
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hi : IntegrableOn (fun _ : ℝ => C) (Ioc 0 1) volume :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  apply hi.mono' (zeta_rate_meas hσ hq hs).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (local_majorant hσ hq hs hM hb (Ioc_subset_Icc_self hr))
    (norm_nonneg _)

theorem path_formula (hs : 1 < s.re) :
    zeta (line σ q 1) s - zeta σ s = 2*s * pathZeta hσ hq s := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => conformal_zeta hσ hq hs r) (zeta_rate_interval hσ hq hs)
  have hz : line σ q 0 = σ := by funext z; simp [line]
  rw [intervalIntegral.integral_const_mul,hz] at he
  exact he.symm

theorem path_holomorphic (hs : 1 < s.re) : DifferentiableAt ℂ (pathZeta hσ hq) s := by
  have hn (z : ℂ) (hz : 1 < z.re) : 2*z ≠ 0 := mul_ne_zero (by norm_num)
    (fun hh => by simp [hh] at hz; linarith)
  have hd := ((zeta_holomorphic (line_cont hσ hq 1) hs).1.sub (zeta_holomorphic hσ hs).1).div
    (differentiableAt_const (2:ℂ) |>.mul differentiableAt_id) (hn s hs)
  apply hd.congr_of_eventuallyEq
  filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with z hz
  change pathZeta hσ hq z = (zeta (line σ q 1) z - zeta σ z) / (2*z)
  rw [path_formula hσ hq hz,mul_div_cancel_left₀ _ (hn z hz)]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## MellinDisk -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {q : ℂ → ℝ} (hq : ContinuousOn q (closedBall 0 1))

variable {s : ℂ}

include hq in
theorem local_holomorphic (hs : 1 < s.re) :
    DifferentiableAt ℂ (localZeta hσ q) s := by
  obtain ⟨M,hM,hb⟩ := probe_bounded hq
  let a := (1+s.re)/2
  let b := s.re+1
  let U := {z : ℂ | a < z.re ∧ z.re < b}
  have ha : 1 < a := by dsimp [a]; linarith
  have hb' : 1 < b := by dsimp [b]; linarith
  have hu : IsOpen U := isOpen_Ioo.preimage Complex.continuous_re
  have hsu : s ∈ U := by change a < s.re ∧ s.re < b; dsimp [a,b]; constructor <;> linarith
  let f := fun i z => term σ i z * (coefficientAt hσ (diskProbe q) i : ℂ)
  have hf (i) : DifferentiableOn ℂ (f i) U := ((differentiable_term hσ i).mul_const _).differentiableOn
  have hsum := ((power_sum hσ ha).add (power_sum hσ hb')).mul_right M
  have hle (i : ℕ) (z : ℂ) (hz : z ∈ U) :
      ‖f i z‖ ≤ (minMax σ i ^ (-a) + minMax σ i ^ (-b)) * M := by
    have hp := minMax_pos hσ i
    unfold f
    rw [norm_mul,norm_term hσ,Complex.norm_real]
    apply mul_le_mul _ (coefficient_bound hσ (probe_meas hq) hb i) (norm_nonneg _)
      (add_nonneg (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg hp.le _))
    rcases le_total 1 (minMax σ i) with h|h
    · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_le h (neg_le_neg hz.1.le))
        (Real.rpow_nonneg hp.le _)
    · exact le_add_of_nonneg_of_le (Real.rpow_nonneg hp.le _)
        (Real.rpow_le_rpow_of_exponent_ge hp h (neg_le_neg hz.2.le))
  rw [← show localZeta hσ (diskProbe q) = localZeta hσ q from funext (local_zeta_probe hσ q)]
  exact (Complex.differentiableOn_tsum_of_summable_norm hsum hf hu hle).differentiableAt
    (hu.mem_nhds hsu)

theorem relative_disk (hs : 1 < s.re) :
    zeta q s - zeta (fun _ => 0) s =
    2*s * pathZeta (σ := fun _ => 0) continuousOn_const hq s := by
  have hh := path_formula (σ := fun _ => 0) continuousOn_const hq hs
  rwa [show line (fun _ => 0) q 1 = q by funext z; simp [line]] at hh

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ThermalLong -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {q : ℂ → ℝ} (hq : ContinuousOn q (closedBall 0 1))
variable {ε : ℝ}
open Asymptotics

def beyond (ε : ℝ) (f : ℝ → ℝ) : ℝ → ℂ := (Ioi ε).indicator (fun t => (f t : ℂ))

def tailZeta (ε : ℝ) (f : ℝ → ℝ) (s : ℂ) :=
  _root_.mellin (beyond ε f) s * (Complex.Gamma s)⁻¹

theorem beyond_local {f : ℝ → ℝ} (hc : ContinuousOn f (Ioi 0)) (ε : ℝ) :
    LocallyIntegrableOn (beyond ε f) (Ioi 0) := by
  rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
  intro K hK hk
  have hi := (Complex.continuous_ofReal.comp_continuousOn (hc.mono hK)).integrableOn_compact
    (μ := volume) hk
  exact hi.indicator measurableSet_Ioi

theorem beyond_zero (hε : 0 < ε) (f : ℝ → ℝ) (b : ℝ) :
    beyond ε f =O[𝓝[>] 0] (fun t : ℝ => t ^ (-b)) := by
  apply IsBigO.of_bound 0
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)] with t ht
  rw [beyond,indicator_of_notMem (show t ∉ Ioi ε from not_lt_of_ge ht.le),norm_zero,zero_mul]

theorem beyond_decay {f : ℝ → ℝ} {a C : ℝ} (hf : ∀ t : ℝ, 1 ≤ t →
    ‖f t‖ ≤ C * Real.exp (-t*a)) (ε : ℝ) :
    beyond ε f =O[atTop] fun t => Real.exp (-a*t) := by
  apply IsBigO.of_bound C
  filter_upwards [eventually_gt_atTop ε,eventually_ge_atTop (1:ℝ)] with t ht h
  rw [beyond,indicator_of_mem (show t ∈ Ioi ε from ht),Complex.norm_real,Real.norm_eq_abs (Real.exp _),
    abs_of_pos (Real.exp_pos _),neg_mul,mul_comm a,← neg_mul]
  exact hf t h

theorem long_entire {f : ℝ → ℝ} {a C : ℝ} (ha : 0 < a)
    (hc : ContinuousOn f (Ioi 0)) (hf : ∀ t : ℝ, 1 ≤ t → ‖f t‖ ≤ C * Real.exp (-t*a))
    (hε : 0 < ε) :
    Differentiable ℂ (_root_.mellin (beyond ε f)) := by
  intro s
  exact mellin_differentiableAt_of_isBigO_rpow_exp ha (beyond_local hc ε)
    (beyond_decay hf ε) (beyond_zero hε f (s.re-1)) (by linarith)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ThermalTail -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {q : ℂ → ℝ} (hq : ContinuousOn q (closedBall 0 1))
variable {ε : ℝ}
open Asymptotics

theorem reciprocal_at_zero : HasDerivAt (fun s : ℂ => (Complex.Gamma s)⁻¹) 1 0 := by
  let g := fun s : ℂ => (Complex.Gamma s)⁻¹
  have hd : Differentiable ℂ g := Complex.differentiable_one_div_Gamma
  have h := (hasDerivAt_id' (0:ℂ)).mul
    ((hd.comp (differentiable_id.add_const 1)).differentiableAt (x := 0) |>.hasDerivAt)
  rw [show (fun z : ℂ => (Complex.Gamma z)⁻¹) = (fun z : ℂ => z * g (z+1)) from
    funext Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one]
  simpa only [Function.comp_apply,id_eq,zero_mul,add_zero,zero_add,one_mul,
    g,Complex.Gamma_one,inv_one] using h

theorem tail_derivative {f : ℝ → ℝ}
    (h : Differentiable ℂ (_root_.mellin (beyond ε f))) :
    HasDerivAt (tailZeta ε f) (_root_.mellin (beyond ε f) 0) 0 := by
  simpa only [tailZeta,Complex.Gamma_zero,inv_zero,mul_zero,mul_one,zero_add] using
    (h 0).hasDerivAt.mul reciprocal_at_zero

theorem tail_value (hε : 0 < ε) (f : ℝ → ℝ) :
    _root_.mellin (beyond ε f) 0 =
    ∫ t in Ioi ε, (f t : ℂ) / (t : ℂ) := by
  simp_rw [_root_.mellin,beyond,← indicator_smul,smul_eq_mul]
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict_of_subset
    (Ioi_subset_Ioi hε.le)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only
  rw [zero_sub,Complex.cpow_neg,Complex.cpow_one,div_eq_mul_inv,mul_comm]

theorem tail_zero (ε : ℝ) (f : ℝ → ℝ) : tailZeta ε f 0 = 0 := by
  rw [tailZeta,Complex.Gamma_zero,inv_zero,mul_zero]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ThermalDisk -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {q : ℂ → ℝ} (hq : ContinuousOn q (closedBall 0 1))
variable {ε : ℝ}
open Asymptotics

include hq in
theorem probe_time_diff (t : ℝ) (ht : 0 < t) :
    DifferentiableAt ℝ (localHeat hσ (diskProbe q)) t := by
  obtain ⟨_,_,hb⟩ := probe_bounded hq
  exact (local_derivative hσ (probe_meas hq) hb ht).differentiableAt

theorem local_probe (q : ℂ → ℝ) : localHeat hσ (diskProbe q) = localHeat hσ q := by
  funext t
  apply integral_congr_ae
  filter_upwards [diagonal_supported hσ t] with z hz
  by_cases hd : z ∈ D
  · rw [diskProbe,indicator_of_mem (ball_subset_closedBall hd)]
  · rw [hz hd,mul_zero,mul_zero]

include hq in
theorem local_time_diff {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (localHeat hσ q) t := by
  rw [← local_probe hσ q]
  exact probe_time_diff hσ hq t ht

include hq in
theorem local_decay :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      ‖localHeat hσ q t‖ ≤ C * Real.exp (-t * minMax σ 0) := by
  obtain ⟨M,hM,hb⟩ := probe_bounded hq
  obtain ⟨C,hC,h⟩ := heat_large hσ
  refine ⟨M*C,mul_pos hM hC,fun t ht => ?_⟩
  rw [← local_probe hσ q,mul_assoc]
  exact (local_bound hσ (probe_meas hq) hb (zero_lt_one.trans_le ht)).trans
    (mul_le_mul_of_nonneg_left (h t ht) hM.le)

include hq in
theorem local_tail_entire (hε : 0 < ε) :
    Differentiable ℂ (tailZeta ε (localHeat hσ q)) := by
  obtain ⟨_,_,h⟩ := local_decay hσ hq
  exact (long_entire (minMax_pos hσ 0)
    (fun _ ht => (local_time_diff hσ hq ht).continuousAt.continuousWithinAt) h hε).mul
    Complex.differentiable_one_div_Gamma

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ThermalIntegral -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {q : ℂ → ℝ} (hq : ContinuousOn q (closedBall 0 1))
variable {ε : ℝ}
open Asymptotics

include hσ
theorem heat_positive {t : ℝ} (ht : 0 < t) : 0 < heat σ t :=
  ((heat_bound hσ).choose_spec.2 t ht).1

theorem heat_decay_from (hε : 0 < ε) {t : ℝ} (ht : ε ≤ t) :
    heat σ t ≤ heat σ ε * Real.exp (minMax σ 0 * ε) * Real.exp (-minMax σ 0 * t) := by
  obtain ⟨_,_,hg⟩ := geometric_majorant hσ
  rw [mul_assoc,← Real.exp_add,heat,heat,← tsum_mul_right]
  apply (hg t (hε.trans_le ht)).1.tsum_le_tsum _ ((hg ε hε).1.mul_right _)
  intro i
  rw [← Real.exp_add,Real.exp_le_exp]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr
    (minMax_mono hσ (Nat.zero_le i)))]

theorem heat_integrable_from (hε : 0 < ε) : IntegrableOn (heat σ) (Ioi ε) := by
  have hi := (integrableOn_exp_mul_Ioi (neg_neg_of_pos (minMax_pos hσ 0)) ε).const_mul
    (heat σ ε * Real.exp (minMax σ 0 * ε))
  have hc : ContinuousOn (heat σ) (Ioi ε) := fun _ ht =>
    (heat_derivative hσ (hε.trans ht)).1.continuousAt.continuousWithinAt
  apply hi.mono' (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs,abs_of_pos (heat_positive hσ (hε.trans ht))]
  exact heat_decay_from hσ hε (le_of_lt ht)

theorem integral_log_time (hε : 0 < ε) :
    IntegrableOn (fun t => heat σ t / t) (Ioi ε) := by
  have hc : ContinuousOn (fun t => heat σ t / t) (Ioi ε) :=
    (show ContinuousOn (heat σ) (Ioi ε) from fun _ ht =>
      (heat_derivative hσ (hε.trans ht)).1.continuousAt.continuousWithinAt).div
      continuousOn_id (fun _ ht => (hε.trans ht).ne')
  apply ((heat_integrable_from hσ hε).mul_const ε⁻¹).mono'
    (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  have hp := heat_positive hσ (hε.trans ht)
  rw [Real.norm_eq_abs,abs_of_pos (div_pos hp (hε.trans ht)),div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hε (le_of_lt ht)) hp.le

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ThermalCutoff -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {q : ℂ → ℝ} (hq : ContinuousOn q (closedBall 0 1))
variable {ε : ℝ}
open Asymptotics

/-- The negative proper-time integral with a strictly positive lower cutoff. -/
def cutoffLog (σ : ℂ → ℝ) (ε : ℝ) := -(∫ t in Ioi ε, heat σ t / t)

include hσ
theorem heat_tail_entire (hε : 0 < ε) :
    Differentiable ℂ (_root_.mellin (beyond ε (heat σ))) := by
  obtain ⟨C,_,h⟩ := heat_large hσ
  have hc : ContinuousOn (heat σ) (Ioi 0) := fun _ ht =>
    (heat_derivative hσ ht).1.continuousAt.continuousWithinAt
  refine long_entire (C := C) (minMax_pos hσ 0) hc (fun t ht => ?_) hε
  rw [Real.norm_eq_abs,abs_of_pos (heat_positive hσ (zero_lt_one.trans_le ht))]
  exact h t ht

theorem tail_zeta_entire (hε : 0 < ε) :
    Differentiable ℂ (tailZeta ε (heat σ)) :=
  (heat_tail_entire hσ hε).mul Complex.differentiable_one_div_Gamma

theorem cutoff_identification (hε : 0 < ε) :
    (cutoffLog σ ε : ℂ) = -deriv (tailZeta ε (heat σ)) 0 := by
  rw [(tail_derivative (heat_tail_entire hσ hε)).deriv,tail_value hε,
    cutoffLog,Complex.ofReal_neg,← integral_complex_ofReal]
  simp only [Complex.ofReal_div]

include hq in
theorem local_time_limit : Tendsto (localHeat hσ q) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := local_decay hσ hq
  have ht : Tendsto (fun t : ℝ => -t * minMax σ 0) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const (minMax_pos hσ 0))).congr'
      (Eventually.of_forall fun _ => (neg_mul _ _).symm)
  have he := (Real.tendsto_exp_atBot.comp ht).const_mul C
  rw [mul_zero] at he
  exact squeeze_zero_norm' (eventually_atTop.2 ⟨1,h⟩) he

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ThermalShift -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {q : ℂ → ℝ} (hq : ContinuousOn q (closedBall 0 1))
variable {ε : ℝ}
open Asymptotics

def speed (r t : ℝ) := 2 * flux (line_cont hσ hq r) q t / t

theorem speed_meas (r : ℝ) : Measurable (speed hσ hq r) := by
  unfold speed flux
  fun_prop

theorem speed_eq (r : ℝ) {t : ℝ} (ht : 0 < t) :
    speed hσ hq r t = -2 * deriv (localHeat (line_cont hσ hq r) q) t := by
  unfold speed flux
  field_simp

theorem speed_deriv (r : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => heat (line σ q s) t / t) (speed hσ hq r t) r := by
  have h := (conformal_heat hσ hq ht r).div_const t
  rw [speed_eq hσ hq r ht]
  convert h using 1
  field_simp

theorem speed_bound {M : ℝ} (hM : 0 < M) (hb : ∀ z, ‖diskProbe q z‖ ≤ M)
    {r : ℝ} (hr : ‖r‖ ≤ 1) {t : ℝ} (ht : 0 < t) :
    ‖speed hσ hq r t‖ ≤ 4 * M * (heat (shift σ (M+halfShift)) t / t) := by
  rw [speed,norm_div,norm_mul,Real.norm_of_nonneg ht.le,Real.norm_of_nonneg
    (by norm_num : (0:ℝ) ≤ 2)]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (uniform_flux hσ hq hM hb hr ht) (by norm_num : (0:ℝ) ≤ 2)) ht.le).trans_eq ?_
  ring

theorem speed_integral (hε : 0 < ε) :
    IntegrableOn (speed hσ hq 0) (Ioi ε) ∧
    HasDerivAt (fun s => ∫ t in Ioi ε, heat (line σ q s) t / t)
      (∫ t in Ioi ε, speed hσ hq 0 t) 0 := by
  obtain ⟨M,hM,hb⟩ := probe_bounded hq
  have hi (r : ℝ) := integral_log_time (line_cont hσ hq r) hε
  have hm : ContinuousOn (shift σ (M+halfShift)) (closedBall 0 1) :=
    hσ.add continuousOn_const
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r t => heat (line σ q r) t / t) (F' := speed hσ hq) (x₀ := (0:ℝ))
    one_pos (Eventually.of_forall fun r => (hi r).1) (hi 0)
    (speed_meas hσ hq 0).aestronglyMeasurable ?_
    ((integral_log_time hm hε).const_mul (4*M)) ?_
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    intro r hr
    exact speed_bound hσ hq hM hb (mem_ball_zero_iff.mp hr).le (hε.trans ht)
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact fun r _ => speed_deriv hσ hq r (hε.trans ht)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ThermalDerivative -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {q : ℂ → ℝ} (hq : ContinuousOn q (closedBall 0 1))
variable {ε : ℝ}
open Asymptotics

theorem local_heat_eq {τ : ℂ → ℝ} (hτ : ContinuousOn τ (closedBall 0 1)) (he : τ = σ)
    (q : ℂ → ℝ) : localHeat hτ q = localHeat hσ q := by
  subst τ
  rfl

theorem speed_eval (hε : 0 < ε) :
    (∫ t in Ioi ε, speed hσ hq 0 t) = 2 * localHeat hσ q ε := by
  have hh (t : ℝ) (ht : t ∈ Ici ε) :
      HasDerivAt (fun u => -2 * localHeat hσ q u) (speed hσ hq 0 t) t := by
    have hp := hε.trans_le ht
    rw [speed_eq hσ hq 0 hp,local_heat_eq hσ (line_cont hσ hq 0)
      (by funext z; simp [line]) q]
    exact (local_time_diff hσ hq hp).hasDerivAt.const_mul _
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' hh (speed_integral hσ hq hε).1
    ((local_time_limit hσ hq).const_mul (-2))
  rw [he]
  ring

include hq in
theorem cutoff_first (hε : 0 < ε) :
    HasDerivAt (fun r => cutoffLog (line σ q r) ε) (-2 * localHeat hσ q ε) 0 := by
  have h := (speed_integral hσ hq hε).2.neg
  rw [speed_eval hσ hq hε,← neg_mul] at h
  exact h

/-- The positive-cutoff logarithm varies by the localized heat trace at
the cutoff itself. The limit as the cutoff vanishes is a separate issue. -/
theorem cutoff_conformal (hε : 0 < ε) (r : ℝ) :
    HasDerivAt (fun u => cutoffLog (line σ q u) ε)
      (-2 * localHeat (line_cont hσ hq r) q ε) r := by
  have h := cutoff_first (line_cont hσ hq r) hq hε
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at h ⊢
  have hz : line (line σ q r) q 0 = line σ q r := by funext z; simp [line]
  simp only [zero_add,hz] at h
  simp only [line_add σ q r]
  exact h

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ThermalPath -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {q : ℂ → ℝ} (hq : ContinuousOn q (closedBall 0 1))
variable {ε : ℝ}
open Asymptotics

def averageHeat (t : ℝ) := ∫ r in (0:ℝ)..1, localHeat (line_cont hσ hq r) q t

theorem probe_uniform {M : ℝ} (hM : 0 < M) (hb : ∀ z, ‖diskProbe q z‖ ≤ M)
    (hε : 0 < ε) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    ‖localHeat (line_cont hσ hq r) q ε‖ ≤ M * heat (shift σ M) ε := by
  rw [← local_probe _ q]
  refine (local_bound (line_cont hσ hq r) (probe_meas hq) hb hε).trans ?_
  apply mul_le_mul_of_nonneg_left _ hM.le
  apply heat_order (line_cont hσ hq r) (hσ.add continuousOn_const) _ hε
  intro z hz
  have hv := hb z
  rw [diskProbe,indicator_of_mem (ball_subset_closedBall hz),Real.norm_eq_abs] at hv
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans hv) hr.1).trans (mul_le_of_le_one_left hM.le hr.2))

theorem average_integrable (hε : 0 < ε) :
    IntervalIntegrable (fun r => -2 * localHeat (line_cont hσ hq r) q ε) volume 0 1 := by
  obtain ⟨M,hM,hb⟩ := probe_bounded hq
  let C := ‖(-2:ℝ)‖ * (M * heat (shift σ M) ε)
  have he : (fun r => -2 * localHeat (line_cont hσ hq r) q ε) =
      deriv (fun u => cutoffLog (line σ q u) ε) :=
    funext fun r => (cutoff_conformal hσ hq hε r).deriv.symm
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hi : IntegrableOn (fun _ : ℝ => C) (Ioc 0 1) volume :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  apply hi.mono' (by rw [he]; exact (measurable_deriv _).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (probe_uniform hσ hq hM hb hε (Ioc_subset_Icc_self hr))
    (norm_nonneg _)

theorem cutoff_formula (hε : 0 < ε) :
    cutoffLog (line σ q 1) ε - cutoffLog σ ε = -2 * averageHeat hσ hq ε := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => cutoff_conformal hσ hq hε r) (average_integrable hσ hq hε)
  rw [intervalIntegral.integral_const_mul,
    show line σ q 0 = σ by funext z; simp [line]] at he
  exact he.symm

theorem cutoff_disk (hε : 0 < ε) :
    cutoffLog q ε - cutoffLog (fun _ => 0) ε =
      -2 * averageHeat (σ := fun _ => 0) continuousOn_const hq ε := by
  have he := cutoff_formula (σ := fun _ => 0) continuousOn_const hq hε
  rwa [show line (fun _ => 0) q 1 = q by funext z; simp [line]] at he

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## TrianglePower -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {q : ℂ → ℝ} (hq : ContinuousOn q (closedBall 0 1))
variable {ε : ℝ}
open Asymptotics

variable {s : ℂ}

theorem primitive_power (hs : 0 < s.re) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s-1)) (Ioc 0 u) ∧
    (∫ t in Ioc (0:ℝ) u, (t : ℂ) ^ (s-1)) = (u : ℂ)^s / s := by
  have h : -1 < (s-1).re := by simp; linarith
  have hn : s ≠ 0 := by intro he; simp [he] at hs
  rw [
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le,← intervalIntegral.integral_of_le hu.le]
  refine ⟨intervalIntegral.intervalIntegrable_cpow' h, ?_⟩
  rw [integral_cpow (Or.inl h), sub_add_cancel, Complex.ofReal_zero, Complex.zero_cpow hn, sub_zero]

theorem primitive_norm (hs : 0 < s.re) {u : ℝ} (hu : 0 < u) :
    (∫ t in Ioc (0:ℝ) u, ‖(t : ℂ) ^ (s-1)‖) = u^s.re / s.re := by
  rw [integral_congr_ae (g := fun t : ℝ => t^(s.re-1)) ?_,
    ← intervalIntegral.integral_of_le hu.le,integral_rpow (Or.inl (by linarith)),
    sub_add_cancel,Real.zero_rpow hs.ne',sub_zero]
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht.1,Complex.sub_re,Complex.one_re]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## TriangleKernel -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {q : ℂ → ℝ} (hq : ContinuousOn q (closedBall 0 1))
variable {ε : ℝ}
open Asymptotics

variable {s : ℂ}

def triangle (σ : ℂ → ℝ) (s : ℂ) (u t : ℝ) :=
  (Ioc 0 u).indicator (fun v : ℝ => (v:ℂ)^(s-1)) t * ((heat σ u / u : ℝ) : ℂ)

include hσ in
theorem triangle_measurable (s : ℂ) :
    Measurable (Function.uncurry (triangle σ s)) := by
  have hc : ContinuousOn (heat σ) (Ioi 0) := fun _ ht =>
    (heat_derivative hσ ht).1.continuousAt.continuousWithinAt
  have hm : Measurable ((Ioi 0).indicator (heat σ)) :=
    hc.measurable_piecewise continuous_zero.continuousOn measurableSet_Ioi
  have h : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioc 0 p.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  have he : Function.uncurry (triangle σ s) = fun p : ℝ × ℝ =>
      {p : ℝ × ℝ | p.2 ∈ Ioc 0 p.1}.indicator (fun a => (a.2:ℂ)^(s-1)) p *
      (((Ioi 0).indicator (heat σ) p.1 / p.1 : ℝ) : ℂ) := by
    ext1 p
    by_cases hp : p.2 ∈ Ioc 0 p.1
    · rw [indicator_of_mem (show p.1 ∈ Ioi 0 from hp.1.trans_le hp.2)]
      rfl
    · rw [indicator_of_notMem (show p ∉ {a : ℝ × ℝ | a.2 ∈ Ioc 0 a.1} from hp),zero_mul]
      simp only [Function.uncurry,triangle,indicator_of_notMem hp,zero_mul]
  rw [he]
  exact (Measurable.indicator (by fun_prop) h).mul (by fun_prop)

theorem triangle_integrable (σ : ℂ → ℝ) (hs : 0 < s.re) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (triangle σ s u) (Ioi 0) := by
  have hi := (primitive_power hs hu).1
  have hj := hi.integrable_indicator measurableSet_Ioc
  exact (hj.mul_const _).integrableOn

theorem triangle_integral (σ : ℂ → ℝ) (hs : 0 < s.re) {u : ℝ} (hu : 0 < u) :
    (∫ t in Ioi (0:ℝ), triangle σ s u t) = transform s (heat σ) u / s := by
  simp only [triangle]
  rw [integral_mul_const,integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self,(primitive_power hs hu).2,
    Complex.ofReal_div,transform,← sub_add_cancel s 1,Complex.cpow_add _ _ (by exact_mod_cast hu.ne'),
    Complex.cpow_one,sub_add_cancel]
  have hn : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  field_simp

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## TriangleFubini -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {q : ℂ → ℝ} (hq : ContinuousOn q (closedBall 0 1))
variable {ε : ℝ}
open Asymptotics

variable {s : ℂ}

theorem triangle_norm (σ : ℂ → ℝ) (hs : 0 < s.re) {u : ℝ} (hu : 0 < u) :
    (∫ t in Ioi (0:ℝ), ‖triangle σ s u t‖) = ‖transform s (heat σ) u‖ / s.re := by
  simp only [triangle,norm_mul,norm_indicator_eq_indicator_norm]
  rw [integral_mul_const,integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self,primitive_norm hs hu,
    Complex.ofReal_div,norm_div,Complex.norm_real u,Real.norm_eq_abs,abs_of_pos hu,
    transform,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hu,Complex.sub_re,Complex.one_re,
    Real.rpow_sub_one hu.ne']
  ring

include hσ in
theorem triangle_fubini (hs : 1 < s.re) :
    Integrable (Function.uncurry (triangle σ s))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hp := zero_lt_one.trans hs
  rw [integrable_prod_iff (triangle_measurable hσ s).aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    exact triangle_integrable σ hp hu
  · apply ((transform_integrable hσ hs).norm.div_const s.re).congr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    exact (triangle_norm σ hp hu).symm

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## TriangleCutoff -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {q : ℂ → ℝ} (hq : ContinuousOn q (closedBall 0 1))
variable {ε : ℝ}
open Asymptotics

variable {s : ℂ}

theorem triangle_vertical (σ : ℂ → ℝ) (s : ℂ) {t : ℝ} (ht : 0 < t) :
    (∫ u in Ioi (0:ℝ), triangle σ s u t) = -transform s (cutoffLog σ) t := by
  have he : (fun u => triangle σ s u t) =
      (Ici t).indicator (fun u => (t : ℂ)^(s-1) * ((heat σ u / u : ℝ) : ℂ)) := by
    funext u
    by_cases h : t ≤ u
    · rw [triangle,indicator_of_mem (show t ∈ Ioc 0 u from ⟨ht,h⟩),
        indicator_of_mem (show u ∈ Ici t from h)]
    · rw [triangle,indicator_of_notMem (show t ∉ Ioc 0 u from fun hh => h hh.2),
        indicator_of_notMem (show u ∉ Ici t from h),zero_mul]
  rw [he,integral_indicator measurableSet_Ici,
    Measure.restrict_restrict_of_subset (Ici_subset_Ioi.mpr ht),
    ← restrict_Ioi_eq_restrict_Ici,integral_const_mul,integral_complex_ofReal,
    transform,cutoffLog,Complex.ofReal_neg,mul_neg,neg_neg]

include hσ
theorem cutoff_integrable (hs : 1 < s.re) :
    IntegrableOn (transform s (cutoffLog σ)) (Ioi 0) := by
  apply (triangle_fubini hσ hs).integral_prod_right.neg.congr
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  exact (congrArg Neg.neg (triangle_vertical σ s ht)).trans (neg_neg _)

theorem cutoff_mellin (hs : 1 < s.re) :
    (∫ t in Ioi (0:ℝ), transform s (cutoffLog σ) t) =
      -(zeta σ s * Complex.Gamma s / s) := by
  have he := integral_integral_swap (triangle_fubini hσ hs)
  rw [← mellin hσ hs,← integral_div,← neg_inj,neg_neg,← integral_neg]
  refine Eq.trans ?_ (he.symm.trans ?_)
  · exact setIntegral_congr_fun measurableSet_Ioi (fun _ ht => (triangle_vertical σ s ht).symm)
  · exact setIntegral_congr_fun measurableSet_Ioi
      (fun _ ht => triangle_integral σ (zero_lt_one.trans hs) ht)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## TriangleAverage -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {q : ℂ → ℝ} (hq : ContinuousOn q (closedBall 0 1))
variable {ε : ℝ}
open Asymptotics

variable {s : ℂ}

def liftTime (f : ℝ → ℝ) (t : ℝ) : ℂ := f t

include hσ in
theorem heat_mellin (hs : 1 < s.re) :
    HasMellin (liftTime (heat σ)) s (zeta σ s * Complex.Gamma s) :=
  ⟨transform_integrable hσ hs,mellin hσ hs⟩

theorem average_transform (s : ℂ) {t : ℝ} (ht : 0 < t) :
    transform s (averageHeat hσ hq) t =
    (transform s (cutoffLog σ) t - transform s (cutoffLog (line σ q 1)) t) / 2 := by
  have he := cutoff_formula hσ hq ht
  simp only [transform]
  rw [← mul_sub,← Complex.ofReal_sub,← neg_sub (cutoffLog (line σ q 1) t),he]
  push_cast
  ring

theorem average_mellin (hs : 1 < s.re) :
    HasMellin (liftTime (averageHeat hσ hq)) s (pathZeta hσ hq s * Complex.Gamma s) := by
  have hi := cutoff_integrable hσ hs
  have hj := cutoff_integrable (line_cont hσ hq 1) hs
  constructor
  · apply ((hi.sub hj).div_const 2).congr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact (average_transform hσ hq s ht).symm
  · change (∫ t in Ioi 0, transform s (averageHeat hσ hq) t) = _
    rw [setIntegral_congr_fun measurableSet_Ioi (fun _ ht => average_transform hσ hq s ht),
      integral_div,integral_sub hi hj,cutoff_mellin hσ hs,cutoff_mellin (line_cont hσ hq 1) hs]
    have hn : s ≠ 0 := by intro he; simp [he] at hs; linarith
    rw [sub_eq_iff_eq_add.mp (path_formula hσ hq hs)]
    field_simp
    ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## TriangleTime -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {q : ℂ → ℝ} (hq : ContinuousOn q (closedBall 0 1))
variable {ε : ℝ}
open Asymptotics

variable {s : ℂ}

include hσ in
theorem cutoff_between {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    cutoffLog σ b = (∫ x in a..b, heat σ x / x) + cutoffLog σ a := by
  have he := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    ((integral_log_time hσ ha).mono_set (Ioc_subset_Ioi_self (b := b)))
    (integral_log_time hσ (ha.trans_le hab))
  rw [Ioc_union_Ioi_eq_Ioi hab] at he
  rw [intervalIntegral.integral_of_le hab,cutoffLog,cutoffLog,he]
  ring

include hσ in
theorem cutoff_time (hε : 0 < ε) : HasDerivAt (cutoffLog σ) (heat σ ε / ε) ε := by
  obtain ⟨a,ha,h⟩ := exists_between hε
  have hi := integral_log_time hσ ha
  have hj := (intervalIntegrable_iff_integrableOn_Ioc_of_le h.le).mpr
    (hi.mono_set Ioc_subset_Ioi_self)
  have hd := intervalIntegral.integral_hasDerivAt_right hj
    ⟨Ioi a,lt_mem_nhds h,hi.aestronglyMeasurable⟩
    ((heat_derivative hσ hε).1.continuousAt.div continuousAt_id hε.ne')
  apply (hd.add_const (cutoffLog σ a)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds h] with b hb
  exact cutoff_between hσ ha hb.le

theorem average_time (hε : 0 < ε) :
    HasDerivAt (averageHeat hσ hq)
      ((heat σ ε / ε - heat (line σ q 1) ε / ε) / 2) ε := by
  apply (((cutoff_time hσ hε).sub (cutoff_time (line_cont hσ hq 1) hε)).div_const 2).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hε] with t ht
  dsimp
  linarith [cutoff_formula hσ hq ht]

theorem average_continuous : ContinuousOn (averageHeat hσ hq) (Ioi 0) :=
  fun _ ht => (average_time hσ hq ht).continuousAt.continuousWithinAt

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## TriangleDecay -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {q : ℂ → ℝ} (hq : ContinuousOn q (closedBall 0 1))
variable {ε : ℝ}
open Asymptotics

variable {s : ℂ}

theorem average_bound {M : ℝ} (hM : 0 < M) (hb : ∀ z, ‖diskProbe q z‖ ≤ M)
    (hε : 0 < ε) :
    ‖averageHeat hσ hq ε‖ ≤ M * heat (shift σ M) ε := by
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 1) (f := fun r => localHeat (line_cont hσ hq r) q ε)
    (C := M * heat (shift σ M) ε) (fun r hr => by
      rw [uIoc_of_le zero_le_one] at hr
      exact probe_uniform hσ hq hM hb hε (Ioc_subset_Icc_self hr))
  simpa only [sub_zero,abs_one,mul_one] using hh

theorem average_decay : ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
    ‖averageHeat hσ hq t‖ ≤ C * Real.exp (-t*a) := by
  obtain ⟨M,hM,hb⟩ := probe_bounded hq
  have hc : ContinuousOn (shift σ M) (closedBall 0 1) := hσ.add continuousOn_const
  obtain ⟨C,hC,hd⟩ := heat_large hc
  refine ⟨_,M*C,minMax_pos hc 0,mul_pos hM hC,fun t ht => ?_⟩
  rw [mul_assoc]
  exact (average_bound hσ hq hM hb (zero_lt_one.trans_le ht)).trans
    (mul_le_mul_of_nonneg_left (hd t ht) hM.le)

theorem average_entire (hε : 0 < ε) :
    Differentiable ℂ (tailZeta ε (averageHeat hσ hq)) := by
  obtain ⟨_,_,ha,_,h⟩ := average_decay hσ hq
  exact (long_entire ha (average_continuous hσ hq) h hε).mul
    Complex.differentiable_one_div_Gamma

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PoleTerms -/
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

def cutPower (a : ℂ) : ℝ → ℂ :=
  (Ioc 0 1).indicator (fun t : ℝ => (t:ℂ)^a)

def singularTerms (t : ℝ) : ℂ :=
  A * cutPower (-1) t + B * cutPower (-(1/2)) t + C * cutPower 0 t

def subtracted (f : ℝ → ℝ) (t : ℝ) := liftTime f t - singularTerms A B C t

theorem cut_mellin (a : ℂ) (hs : 0 < s.re + a.re) :
    HasMellin (fun t => A * cutPower a t) s (A / (s+a)) := by
  have h : HasMellin (cutPower a) s (1 / (s+a)) := hasMellin_cpow_Ioc a hs
  have hh := hasMellin_const_smul h.1 A
  rwa [h.2,smul_eq_mul,← mul_div_assoc,mul_one] at hh

theorem singular_mellin (hs : 1 < s.re) :
    HasMellin (singularTerms A B C) s (A / (s-1) + B / (s-1/2) + C / s) := by
  have ha := cut_mellin A (-1) (s := s) (by simp; linarith)
  have hb := cut_mellin B (-(1/2)) (s := s) (by norm_num; linarith)
  have hc := cut_mellin C 0 (s := s) (by simp; linarith)
  have h := hasMellin_add ha.1 hb.1
  have he := hasMellin_add h.1 hc.1
  rwa [h.2,ha.2,hb.2,hc.2,add_zero,← sub_eq_add_neg,← sub_eq_add_neg] at he

theorem subtract_mellin {Z : ℂ} (hs : 1 < s.re) (hf : HasMellin (liftTime f) s Z) :
    HasMellin (subtracted A B C f) s
      (Z - (A / (s-1) + B / (s-1/2) + C / s)) := by
  have h := singular_mellin A B C hs
  have he := hasMellin_sub hf.1 h.1
  rwa [h.2,hf.2] at he

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PoleNormalize -/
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

def finitePart (f : ℝ → ℝ) (s : ℂ) : ℂ :=
  _root_.mellin (subtracted A B C f) s + A / (s-1) + B / (s-1/2)

def regularized (f : ℝ → ℝ) (s : ℂ) : ℂ :=
  finitePart A B C f s * (Complex.Gamma s)⁻¹ + C * (Complex.Gamma (s+1))⁻¹

theorem regularized_value (f : ℝ → ℝ) : regularized A B C f 0 = C := by
  simp [regularized,Complex.Gamma_zero,Complex.Gamma_one]

theorem regularized_agrees {Z : ℂ} (hs : 1 < s.re)
    (hf : HasMellin (liftTime f) s (Z * Complex.Gamma s)) :
    regularized A B C f s = Z := by
  have hp := zero_lt_one.trans hs
  have hn : s ≠ 0 := by intro he; simp [he] at hp
  have hg := Complex.Gamma_ne_zero_of_re_pos hp
  have he : (Complex.Gamma (s+1))⁻¹ = (Complex.Gamma s)⁻¹ / s := by
    rw [Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one s]
    exact (mul_div_cancel_left₀ _ hn).symm
  rw [regularized,he,finitePart,(subtract_mellin A B C hs hf).2]
  rw [show Z * Complex.Gamma s - (A / (s-1) + B / (s-1/2) + C / s) +
      A / (s-1) + B / (s-1/2) = Z * Complex.Gamma s - C/s by ring]
  field_simp
  ring


open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {q : ℂ → ℝ} (hq : ContinuousOn q (closedBall 0 1))

include hσ in
theorem regularized_heat (hs : 1 < s.re) :
    regularized A B C (heat σ) s = zeta σ s :=
  regularized_agrees A B C hs (heat_mellin hσ hs)

theorem regularized_average (hs : 1 < s.re) :
    regularized A B C (averageHeat hσ hq) s = pathZeta hσ hq s :=
  regularized_agrees A B C hs (average_mellin hσ hq hs)

theorem relative_regularized (hs : 1 < s.re) :
    zeta q s - zeta (fun _ => 0) s =
      2 * s * regularized A B C (averageHeat (σ := fun _ => 0) continuousOn_const hq) s := by
  rw [regularized_average A B C _ _ hs,relative_disk hq hs]

end DiskDet.Sobolev.DirichletHeat

end
end
