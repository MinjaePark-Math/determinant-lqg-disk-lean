import DiskDet.MetricUndo
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! ## MetricReverse -/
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

variable {σ : ℂ → ℝ} (hs : ContDiff ℝ ∞ σ)

variable {ι : Type} [Fintype ι]

variable (P : MetricPartition ι σ) {L δ t : ℝ}

theorem metric_reverse :
    ∃ M : ℝ, 0 < M ∧ ∀ {α : Type} [Fintype α] (Q : MetricPartition α σ) {B d s : ℝ},
      Q.Cost B → Q.Spread d → 0 < s → ∀ u : Test,
        mass σ u - d*‖values u‖^2 - M*s*(energyForm (scaleTest hs.neg u) + B*‖values u‖^2) ≤
        4*Real.pi*s * localHeat hs.continuous.continuousOn (ampSq u) s := by
  obtain ⟨M,hM,h⟩ := metric_trials hs
  refine ⟨M,hM,?_⟩
  intro α _ Q B d s hB hd ht u
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    h s ht (localMap (Q.reg i) (scaleTest hs.neg u)) (Q.k i))
  simp only [Finset.sum_sub_distrib,undo_local] at he
  rw [undo_partition_mass hs,← Finset.mul_sum,← Finset.mul_sum,partition_local Q _ ht] at he
  have hc := partition_energy hs Q hB (scaleTest hs.neg u)
  rw [undo_mass hs] at hc
  linarith [mul_le_mul_of_nonneg_left hc (mul_pos hM ht).le,
    undo_partition_spread hs Q hd u]

theorem metric_test_bound (u : Test) (ht : 0 < t) (hu : ∀ z, |u.val z| ≤ 1) :
    localHeat hs.continuous.continuousOn (ampSq u) t ≤ heat σ t := by
  let hσ : ContinuousOn σ (closedBall 0 1) := hs.continuous.continuousOn
  rw [← diagonal_integral hσ ht]
  apply integral_mono (probe_test_int hσ ht u) (diagonal_integrable hσ ht)
  intro z
  apply mul_le_of_le_one_left (diagonal_nonneg hσ t z)
  rw [ampSq,← sq_abs]
  simpa using pow_le_pow_left₀ (abs_nonneg _) (hu z) 2

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## SamplingProduct -/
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

variable {σ : ℂ → ℝ} (hs : ContDiff ℝ ∞ σ)

variable {ι : Type} [Fintype ι]

variable (P : MetricPartition ι σ) {L δ t : ℝ}

def MetricPartition.double : MetricPartition (ι × ι) σ where
  p ij z := P.p ij.1 z * P.p ij.2 z
  k ij := (P.k ij.1 + P.k ij.2)/2
  reg ij := (P.reg ij.1).mul (P.reg ij.2)
  pos ij := div_pos (add_pos (P.pos ij.1) (P.pos ij.2)) (by norm_num)
  total z hz := by
    rw [Fintype.sum_prod_type]
    simp only [mul_pow,← Finset.mul_sum,P.total z hz,mul_one]
  mean z hz := by
    rw [Fintype.sum_prod_type]
    have e (x y a b : ℝ) : (x+y)/2*(a*b)^2 = (x*a^2*b^2 + a^2*(y*b^2))/2 := by ring
    simp only [e,← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,
      P.total z hz,P.mean z hz,mul_one,← Finset.sum_mul,one_mul]
    ring

theorem sampling_second (z : ℂ) (hz : z ∈ D) :
    ∑ j, (P.double.k j)^2 * (P.double.p j z)^2 =
    ((∑ i, (P.k i)^2*(P.p i z)^2) + (Real.exp (2*σ z))^2)/2 := by
  rw [Fintype.sum_prod_type]
  have e (x y a b : ℝ) : ((x+y)/2)^2*(a*b)^2 =
      (x^2*a^2*b^2 + a^2*(y^2*b^2) + (2*(x*a^2))*(y*b^2))/4 := by ring
  simp only [MetricPartition.double,e,← Finset.sum_div,Finset.sum_add_distrib,
    ← Finset.mul_sum,P.total z hz,P.mean z hz,mul_one,← Finset.sum_mul,one_mul]
  ring

theorem sampling_unloaded (z : ℂ) :
    ∑ i, (P.k i)^2 * (unloaded σ (P.p i) z)^2 =
      (∑ i, (P.k i)^2 * (P.p i z)^2) / Real.exp (2*σ z) := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [unloaded,mul_pow,Real.exp_neg,two_mul,Real.exp_add,inv_pow,← sq,← mul_assoc,div_eq_mul_inv]

theorem sampling_spread (hd : P.Spread δ) : P.double.Spread (δ/2) := by
  intro z hz
  have h := hd z hz
  rw [sampling_unloaded] at h
  rw [sampling_unloaded,sampling_second P z hz]
  have hp := Real.exp_pos (2*σ z)
  rw [div_le_iff₀ hp] at h ⊢
  linarith

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## SamplingDerivative -/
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

variable {σ : ℂ → ℝ} (hs : ContDiff ℝ ∞ σ)

variable {ι : Type} [Fintype ι]

variable (P : MetricPartition ι σ) {L δ t : ℝ}

theorem sampling_derivative (i j : ι) (v z : ℂ) :
    direction (P.double.p (i,j)) v z =
      P.p i z * direction (P.p j) v z + P.p j z * direction (P.p i) v z := by
  change fderiv ℝ (fun x => P.p i x * P.p j x) z v = _
  rw [fderiv_fun_mul ((P.reg i).differentiable (by simp) z) ((P.reg j).differentiable (by simp) z)]
  rfl

theorem sampling_orthogonal (v z : ℂ) (hz : z ∈ D) :
    ∑ i, P.p i z * direction (P.p i) v z = 0 := by
  have he : (fun x => ∑ i, P.p i x * P.p i x) =ᶠ[𝓝 z] (fun _ => (1:ℝ)) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with x hx
    simpa only [sq] using P.total x hx
  have h := congrArg (fun a : ℂ →L[ℝ] ℝ => a v) (he.fderiv_eq (𝕜 := ℝ))
  have hd (i : ι) := (P.reg i).differentiable (by simp) z
  dsimp only at h
  rw [fderiv_const_apply,ContinuousLinearMap.zero_apply,
    fderiv_fun_sum (A := fun i x => P.p i x * P.p i x) (fun i _ => (hd i).mul (hd i)),
    ContinuousLinearMap.sum_apply] at h
  have he' (i : ι) : fderiv ℝ (fun x => P.p i x * P.p i x) z v =
      2*(P.p i z * direction (P.p i) v z) := by
    rw [fderiv_fun_mul (hd i) (hd i),two_mul]
    rfl
  simp_rw [he',← Finset.mul_sum] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

theorem sampling_direction (v z : ℂ) (hz : z ∈ D) :
    ∑ j, (direction (P.double.p j) v z)^2 = 2*∑ i, (direction (P.p i) v z)^2 := by
  rw [Fintype.sum_prod_type]
  have e (a b x y : ℝ) : (a*y + b*x)^2 =
      a^2*y^2 + x^2*b^2 + 2*(a*x)*(b*y) := by ring
  simp only [sampling_derivative,e,Finset.sum_add_distrib,
    ← Finset.mul_sum,P.total z hz,sampling_orthogonal P v z hz,mul_zero,add_zero,mul_one,
    ← Finset.sum_mul,one_mul,two_mul]

theorem sampling_cost (hL : P.Cost L) : P.double.Cost (2*L) := by
  intro z hz
  have h := hL z hz
  simp only [gradientSq,Finset.sum_add_distrib,sampling_direction P _ z hz] at h ⊢
  linarith

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## SamplingSeed -/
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

variable {σ : ℂ → ℝ} (hs : ContDiff ℝ ∞ σ)

theorem positive_smooth_square {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ z ∈ closedBall (0:ℂ) 1, 0 < f z) :
    ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ ∀ z ∈ D, g z ^ 2 = f z := by
  obtain ⟨x,hx,h⟩ := (isCompact_closedBall (0:ℂ) 1).exists_isMinOn
    ⟨0,mem_closedBall_self zero_le_one⟩ hf.continuous.continuousOn
  let a := f x/2
  have ha : 0 < a := half_pos (hp x hx)
  let F := fun z => a * floorAdjust (f z / a - 1)
  have hd : ContDiff ℝ ∞ floorAdjust := contDiff_const.add
    (contDiff_id.mul Real.smoothTransition.contDiff)
  have hc : ContDiff ℝ ∞ F := contDiff_const.mul (hd.comp ((hf.div_const _).sub contDiff_const))
  have hl (z : ℂ) : 0 < F z := mul_pos ha (floor_positive _)
  refine ⟨fun z => Real.sqrt (F z),hc.sqrt (fun z => (hl z).ne'),fun z hz => ?_⟩
  have he : 1 ≤ f z / a - 1 := by
    rw [le_sub_iff_add_le,le_div_iff₀ ha]
    unfold a
    linarith [show f x ≤ f z from h (ball_subset_closedBall hz)]
  rw [Real.sq_sqrt (hl z).le]
  unfold F floorAdjust
  rw [Real.smoothTransition.one_of_one_le he,mul_one]
  field_simp
  ring

include hs in
theorem metric_seed : Nonempty (MetricPartition Bool σ) := by
  let w := fun z => Real.exp (2*σ z)
  have hw : ContDiff ℝ ∞ w := (contDiff_const.mul hs).exp
  have hn : (closedBall (0:ℂ) 1).Nonempty := ⟨0,mem_closedBall_self zero_le_one⟩
  obtain ⟨x,hx,h⟩ := (isCompact_closedBall (0:ℂ) 1).exists_isMinOn hn hw.continuous.continuousOn
  obtain ⟨y,_,k⟩ := (isCompact_closedBall (0:ℂ) 1).exists_isMaxOn hn hw.continuous.continuousOn
  let a := w x / 2
  let b := w y + 1
  have ha : 0 < a := half_pos (Real.exp_pos _)
  have hl (z) (hz : z ∈ closedBall (0:ℂ) 1) : a < w z :=
    (half_lt_self (Real.exp_pos _)).trans_le (h hz)
  have hr (z) (hz : z ∈ closedBall (0:ℂ) 1) : w z < b :=
    (show w z ≤ w y from k hz).trans_lt (lt_add_one _)
  have hab : 0 < b-a := sub_pos.mpr ((hl x hx).trans (hr x hx))
  obtain ⟨p,hp,he⟩ := positive_smooth_square (f := fun z => (b-w z)/(b-a))
    ((contDiff_const.sub hw).div_const _) (fun z hz => div_pos (sub_pos.mpr (hr z hz)) hab)
  obtain ⟨q,hq,hf⟩ := positive_smooth_square (f := fun z => (w z-a)/(b-a))
    ((hw.sub contDiff_const).div_const _) (fun z hz => div_pos (sub_pos.mpr (hl z hz)) hab)
  refine ⟨⟨fun i => if i then q else p,fun i => if i then b else a,?_,?_,?_,?_⟩⟩
  · intro i
    cases i
    · exact hp
    · exact hq
  · intro i
    cases i
    · exact ha
    · exact ha.trans (sub_pos.mp hab)
  · intro z hz
    simp [he z hz,hf z hz]
    field_simp
    ring
  · intro z hz
    simp [he z hz,hf z hz]
    change b * ((w z-a)/(b-a)) + a * ((b-w z)/(b-a)) = w z
    field_simp
    ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## SamplingChoice -/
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

variable {σ : ℂ → ℝ} (hs : ContDiff ℝ ∞ σ)

variable {ι : Type} [Fintype ι]

variable (P : MetricPartition ι σ) {L δ t : ℝ}

include hs in
theorem sampling_bounded :
    ∃ B : ℝ, 0 < B ∧ P.Cost B ∧ P.Spread B := by
  let f := fun z => (∑ i, gradientSq (P.p i) z) / Real.exp (2*σ z)
  let g := fun z => ∑ i, (P.k i)^2 * (unloaded σ (P.p i) z)^2
  have hf : Continuous f := (continuous_finset_sum _ (fun i _ =>
    gradient_cont (P.reg i))).div (continuous_const.mul hs.continuous).rexp
      (fun _ => (Real.exp_pos _).ne')
  have hg : Continuous g := continuous_finset_sum _ (fun i _ =>
    continuous_const.mul ((unloaded_smooth hs (P.reg i)).continuous.pow 2))
  obtain ⟨K,h⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    (hf.max hg).continuousOn
  have he (z) (hz : z ∈ D) : max (f z) (g z) ≤ K := le_trans
    (Real.le_norm_self _) (h z (ball_subset_closedBall hz))
  refine ⟨max K 1,lt_max_of_lt_right zero_lt_one,fun z hz => ?_,fun z hz => ?_⟩
  · exact (div_le_iff₀ (Real.exp_pos _)).mp (((max_le_iff.mp (he z hz)).1).trans (le_max_left _ _))
  · exact ((max_le_iff.mp (he z hz)).2).trans ((le_max_left _ _).trans
      (le_add_of_nonneg_left (Real.exp_pos _).le))

def partitionAvailable (σ : ℂ → ℝ) (A d : ℝ) : Prop :=
  ∃ (α : Type) (_I : Fintype α) (Q : MetricPartition α σ), Q.Cost A ∧ Q.Spread d

include hs in
theorem sampling_scales :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, partitionAvailable σ (2^n * B) (B/2^n) := by
  obtain ⟨Q⟩ := metric_seed hs
  obtain ⟨B,hB,hc,hd⟩ := sampling_bounded hs Q
  refine ⟨B,hB,?_⟩
  intro n
  induction n with
  | zero =>
    simp only [pow_zero,one_mul,div_one]
    exact ⟨Bool,inferInstance,Q,hc,hd⟩
  | succ n ih =>
    obtain ⟨α,I,R,hL,hr⟩ := ih
    rw [pow_succ',mul_assoc,show B / (2*2^n) = B/2^n/2 by rw [div_div,mul_comm (2:ℝ)]]
    exact ⟨α × α,inferInstance,R.double,sampling_cost R hL,sampling_spread R hr⟩

include hs in
theorem sampling_uniform :
    ∃ B : ℝ, 0 < B ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → partitionAvailable σ (B/s) (2*B*s) := by
  obtain ⟨B,hB,h⟩ := sampling_scales hs
  refine ⟨B,hB,fun s hs' h₁ => ?_⟩
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near ((one_le_div hs').mpr h₁) (by norm_num : (1:ℝ) < 2)
  obtain ⟨α,I,Q,hL,hd⟩ := h n
  have hl : 2^n * B ≤ B/s := by
    simpa only [one_div,inv_mul_eq_div] using mul_le_mul_of_nonneg_right hn hB.le
  have hδ : B / 2^n ≤ 2*B*s := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^n)]
    rw [div_lt_iff₀ hs',pow_succ] at hn'
    linarith [mul_le_mul_of_nonneg_left hn'.le hB.le]
  exact ⟨α,I,Q,fun z hz => (hL z hz).trans (mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le),
    fun z hz => (hd z hz).trans (by gcongr)⟩

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## SamplingBounds -/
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

variable {σ : ℂ → ℝ} (hs : ContDiff ℝ ∞ σ)

variable {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) {t s : ℝ}

include hs in
theorem sampling_upper :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t → t ≤ 1/4 →
      4*Real.pi*t * heat σ t - diskArea σ ≤ K*Real.sqrt t := by
  obtain ⟨B,hB,H⟩ := sampling_uniform hs
  obtain ⟨C,hC,h⟩ := heat_bound hs.continuous.continuousOn
  refine ⟨2*B*Real.pi + 4*Real.pi*B*C,by positivity,fun t ht ht' => ?_⟩
  have hp := Real.sqrt_pos_of_pos ht
  obtain ⟨α,I,P,hL,hd⟩ := H _ hp (Real.sqrt_le_iff.mpr ⟨zero_le_one,by linarith⟩)
  have hu := metric_upper hs P hL hd ht
  rw [show t*(B/Real.sqrt t) = B*Real.sqrt t by
    field_simp
    rw [Real.sq_sqrt ht.le]] at hu
  have hm := (le_div_iff₀ ht).mp (h t ht).2
  linarith [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 4*Real.pi*B*Real.sqrt t)]

theorem sampling_rim_bound (hp : 0 < s) :
    ‖values (localize (rimTest hp) q hq)‖^2 ≤ ∫ z in D, q z ^ 2 := by
  rw [← plain_identity]
  apply setIntegral_mono_on (disk_int ((smooth (localize (rimTest hp) q hq)).continuous.pow 2))
    (disk_int (hq.continuous.pow 2)) measurableSet_ball
  intro z _
  change ((rimTest hp).val z * q z)^2 ≤ _
  rw [mul_pow]
  apply mul_le_of_le_one_left (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (rim_bound hp z)

theorem sampling_rim_energy :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : ℝ) (hp : 0 < s), s ≤ 1/2 →
      s^2 * energyForm (localize (rimTest hp) q hq) ≤ K*s := by
  obtain ⟨K,hK,h⟩ := product_cost hq
  refine ⟨K,hK,fun s hp h' => ?_⟩
  linarith [sampling_rim_bound hq hp,h s hp h']

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## SamplingProbe -/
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

variable {σ : ℂ → ℝ} (hs : ContDiff ℝ ∞ σ)

variable {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) {t s : ℝ}

variable (hσ : ContinuousOn σ (closedBall 0 1))

theorem sampling_disk (q : ℂ → ℝ) (t : ℝ) :
    localHeat hσ q t = ∫ z in D, q z * diagonal hσ t z := by
  rw [localHeat,← integral_indicator (show MeasurableSet D from measurableSet_ball)]
  apply integral_congr_ae
  filter_upwards [diagonal_supported hσ t] with z hz
  by_cases h : z ∈ D
  · rw [indicator_of_mem h]
  rw [indicator_of_notMem h,hz h,mul_zero]

include hσ in
theorem sampling_probe (hc : Continuous q) (ht : 0 < t) :
    IntegrableOn (fun z => q z * diagonal hσ t z) D := by
  obtain ⟨M,_,hb⟩ := probe_bounded hc.continuousOn
  apply (probe_integrable (probe_meas hc.continuousOn) hb
    (diagonal_integrable hσ ht)).integrableOn.congr_fun _ measurableSet_ball
  intro z hz
  dsimp only
  rw [diskProbe,indicator_of_mem (ball_subset_closedBall hz)]

theorem sampling_compare (hs : 0 < s) (ht : 0 < t) :
    localHeat hσ (ampSq (localize (rimTest hs) q hq)) t ≤
      localHeat hσ (fun z => q z ^ 2) t := by
  rw [sampling_disk hσ,sampling_disk hσ]
  apply setIntegral_mono_on
    (sampling_probe hσ ((smooth (localize (rimTest hs) q hq)).continuous.pow 2) ht)
    (sampling_probe hσ (hq.continuous.pow 2) ht) measurableSet_ball
  intro z _
  apply mul_le_mul_of_nonneg_right _ (diagonal_nonneg _ _ _)
  change ((rimTest hs).val z * q z)^2 ≤ _
  rw [mul_pow]
  apply mul_le_of_le_one_left (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (rim_bound hs z)

theorem sampling_add (hc : Continuous q) (B : ℝ) (ht : 0 < t) :
    localHeat hσ (fun z => B + q z) t =
    B * heat σ t + localHeat hσ q t := by
  rw [sampling_disk hσ,sampling_disk hσ]
  simp_rw [add_mul]
  rw [integral_add ((diagonal_integrable hσ ht).integrableOn.const_mul B)
    (sampling_probe hσ hc ht),integral_const_mul,diagonal_disk hσ ht]


end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## SamplingTrial -/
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

variable {σ : ℂ → ℝ} (hs : ContDiff ℝ ∞ σ)

variable {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) {t s : ℝ}

theorem scaled_product (hp : 0 < s) :
    scaleTest hs (localize (rimTest hp) q hq) =
      localize (rimTest hp) (fun z => q z * Real.exp (σ z)) (hq.mul hs.exp) := by
  apply Subtype.ext
  funext z
  exact mul_assoc _ _ _

def probeArea (σ q : ℂ → ℝ) := ∫ z in D, Real.exp (2*σ z)*q z

include hs in
theorem sampling_mass :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : ℝ) (hp : 0 < s), s ≤ 1/2 →
      probeArea σ (fun z => q z ^ 2) - K*s ≤ mass σ (localize (rimTest hp) q hq) := by
  have hr : ContDiff ℝ ∞ (fun z => q z * Real.exp (σ z)) := hq.mul hs.exp
  obtain ⟨K,hK,h⟩ := product_cost hr
  refine ⟨K,hK,fun s hp ht => ?_⟩
  have he : probeArea σ (fun z => q z ^ 2) = ∫ z in D, (q z * Real.exp (σ z))^2 := by
    apply setIntegral_congr_fun measurableSet_ball
    intro z _
    dsimp only
    rw [mul_pow,two_mul,Real.exp_add,sq (Real.exp _),mul_comm]
  rw [he,← scale_norm hs,scaled_product hs hq]
  exact (h s hp ht).trans (sub_le_self _ (by unfold energyForm; positivity))

theorem sampling_loss (B M : ℝ) (hB : 0 < B) (hM : 0 < M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : ℝ) (hp : 0 < s), s ≤ 1/2 →
      let u := localize (rimTest hp) q hq
      probeArea σ (fun z => q z ^ 2) - K*s ≤
        mass σ u - 2*B*s*‖values u‖^2 - M*s^2*(energyForm (scaleTest hs.neg u) + (B/s)*‖values u‖^2) := by
  obtain ⟨K,hK,h⟩ := sampling_mass hs hq
  obtain ⟨A,hA,ha⟩ := sampling_rim_energy (hq.mul hs.neg.exp)
  let R := ∫ z in D, q z ^ 2
  have hr : 0 ≤ R := integral_nonneg (fun z => sq_nonneg _)
  refine ⟨K + M*A + (2*B+M*B)*R,by positivity,fun s hp ht => ?_⟩
  dsimp only
  rw [scaled_product hs.neg hq,mul_add (M*s^2),← mul_assoc (M*s^2) (B/s),
    show M*s^2*(B/s) = M*B*s by field_simp]
  have h₁ := mul_le_mul_of_nonneg_left (ha s hp ht) hM.le
  have h₂ := mul_le_mul_of_nonneg_left (sampling_rim_bound hq hp)
    (show 0 ≤ (2*B+M*B)*s by positivity)
  unfold R
  linarith [h s hp ht]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## SamplingSigned -/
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

variable {σ : ℂ → ℝ} (hs : ContDiff ℝ ∞ σ)

variable {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) {t s : ℝ}

include hq in
theorem sampling_square :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t → t ≤ 1/4 →
      probeArea σ (fun z => q z ^ 2) -
        4*Real.pi*t * localHeat hs.continuous.continuousOn (fun z => q z ^ 2) t ≤ K*Real.sqrt t := by
  obtain ⟨B,hB,H⟩ := sampling_uniform hs
  obtain ⟨M,hM,h⟩ := metric_reverse hs
  obtain ⟨K,hK,hk⟩ := sampling_loss hs hq B M hB hM
  refine ⟨K,hK,fun t ht ht' => ?_⟩
  have hp := Real.sqrt_pos_of_pos ht
  have hl : Real.sqrt t ≤ 1/2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  obtain ⟨α,I,P,hL,hd⟩ := H _ hp (by linarith)
  have hu := hk _ hp hl
  dsimp only at hu
  rw [Real.sq_sqrt ht.le] at hu
  have hc := (hu.trans (h P hL hd ht _)).trans
    (mul_le_mul_of_nonneg_left (sampling_compare hq hs.continuous.continuousOn hp ht) (by positivity))
  linarith

def metricError (q : ℂ → ℝ) (t : ℝ) :=
  probeArea σ q - 4*Real.pi*t * localHeat hs.continuous.continuousOn q t

include hq in
theorem sampling_signed :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t → t ≤ 1/4 →
      metricError hs q t ≤ K*Real.sqrt t := by
  obtain ⟨g,B,hg,hb,he⟩ := amplitude_exists hq
  obtain ⟨K,hK,h⟩ := sampling_square hs hg
  obtain ⟨A,hA,ha⟩ := sampling_upper hs
  refine ⟨K+B*A,by positivity,fun t ht ht' => ?_⟩
  let hσ : ContinuousOn σ (closedBall 0 1) := hs.continuous.continuousOn
  have h₁ : localHeat hσ (fun z => g z ^ 2) t =
      B * heat σ t + localHeat hσ q t := by
    rw [← sampling_add hσ hq.continuous B ht,sampling_disk hσ,sampling_disk hσ]
    exact setIntegral_congr_fun measurableSet_ball fun z hz => by rw [he z hz]
  have h₂ : probeArea σ (fun z => g z ^ 2) = B * diskArea σ + probeArea σ q := by
    have hc : Continuous (fun z => Real.exp (2*σ z)) := (continuous_const.mul hs.continuous).rexp
    rw [diskArea,probeArea,probeArea,← integral_const_mul,
      ← integral_add ((disk_int hc).const_mul B) (disk_int (hc.mul hq.continuous))]
    apply setIntegral_congr_fun measurableSet_ball
    intro z hz
    dsimp only
    rw [he z hz]
    ring
  have hh := h t ht ht'
  rw [h₁,h₂] at hh
  unfold metricError
  linarith [mul_le_mul_of_nonneg_left (ha t ht ht') hb]

theorem metric_neg (q : ℂ → ℝ) (t : ℝ) : metricError hs (-q) t = -metricError hs q t := by
  simp only [metricError,probeArea,localHeat,Pi.neg_apply,neg_mul,integral_neg,mul_neg]
  ring

include hq in
theorem sampling_estimate :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t → t ≤ 1/4 →
      |metricError hs q t| ≤ K*Real.sqrt t := by
  obtain ⟨A,hA,h⟩ := sampling_signed hs hq
  obtain ⟨B,_,h'⟩ := sampling_signed hs (q := -q) hq.neg
  refine ⟨max A B,hA.trans (le_max_left _ _),fun t ht ht' => abs_le.mpr ⟨?_,?_⟩⟩
  · have he := h' t ht ht'
    rw [metric_neg] at he
    exact neg_le.mp (he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)))
  · exact (h t ht ht').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## SamplingLeading -/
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

variable {σ : ℂ → ℝ} (hs : ContDiff ℝ ∞ σ)

variable {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) {t s : ℝ}

include hq in
theorem sampling_remainder :
    (fun t : ℝ => localHeat hs.continuous.continuousOn q t - (probeArea σ q / (4*Real.pi)) / t) =O[𝓝[>] 0]
      (fun t : ℝ => t ^ (-(1/2:ℝ))) := by
  obtain ⟨K,_,hk⟩ := sampling_estimate hs hq
  apply Asymptotics.IsBigO.of_bound (K/(4*Real.pi))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with t ht h'
  have hp : 0 < t := ht
  have hd := hk t hp h'.le
  rw [Real.norm_eq_abs,Real.rpow_neg hp.le,← Real.sqrt_eq_rpow,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (Real.sqrt t)⁻¹)]
  apply le_of_mul_le_mul_left _ (show 0 < 4*Real.pi*t by positivity)
  rw [← abs_of_pos (by positivity : 0 < 4*Real.pi*t),← abs_mul,abs_of_pos (by positivity : 0 < 4*Real.pi*t),
    show 4*Real.pi*t * (localHeat hs.continuous.continuousOn q t - (probeArea σ q / (4*Real.pi)) / t) = -metricError hs q t by
      unfold metricError
      field_simp
      ring,abs_neg]
  refine hd.trans_eq ?_
  field_simp
  rw [Real.sq_sqrt hp.le]


theorem sampling_local_expansion (hq : ContDiff ℝ ∞ q) :
    hasExpansion (localHeat hs.continuous.continuousOn q) (probeArea σ q/(4*Real.pi)) 0 0 (-(1/2)) := by
  simpa only [hasExpansion,zero_div,add_zero] using sampling_remainder hs hq

theorem constant_probe (hσ : ContinuousOn σ (closedBall 0 1)) (ht : 0 < t) :
    localHeat hσ (fun _ => 1) t = heat σ t := by
  simp only [localHeat,one_mul,diagonal_integral hσ ht]

include hs in
theorem sampling_expansion :
    hasExpansion (heat σ) (diskArea σ/(4*Real.pi)) 0 0 (-(1/2)) := by
  have h := sampling_local_expansion hs (q := fun _ => 1) contDiff_const
  simp only [probeArea,mul_one] at h
  unfold hasExpansion at h ⊢
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with t ht
  unfold diskArea
  rw [constant_probe _ ht]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## LeadingBound -/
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

variable {σ : ℂ → ℝ} (hs : ContDiff ℝ ∞ σ)

variable {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) {t s : ℝ}

open Asymptotics
variable {ε : ℝ}

def leadingArea (σ : ℂ → ℝ) := diskArea σ/(4*Real.pi)

include hs in
theorem leading_finite :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t →
      |diskArea σ - 4*Real.pi*t * heat σ t| ≤ K*Real.sqrt t := by
  obtain ⟨K,hK,h⟩ := sampling_estimate hs (q := fun _ => 1) contDiff_const
  obtain ⟨C,hC,hc⟩ := heat_bound hs.continuous.continuousOn
  let B := |diskArea σ| + 4*Real.pi*C
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨max K (2*B),hK.trans (le_max_left _ _),fun t ht => ?_⟩
  by_cases hp : t ≤ 1/4
  · have he := h t ht hp
    rw [metricError,constant_probe _ ht] at he
    simp only [probeArea,mul_one] at he
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  have h₁ : 1/2 ≤ Real.sqrt t := Real.le_sqrt_of_sq_le (by linarith)
  have h₂ := (le_div_iff₀ ht).mp (hc t ht).2
  refine (abs_sub _ _).trans ?_
  rw [abs_of_pos (show 0 < 4*Real.pi*t * heat σ t by have := (hc t ht).1; positivity)]
  refine le_trans (b := B) ?_ (le_trans (b := 2*B*Real.sqrt t) ?_
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)))
  · unfold B
    linarith [mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 4*Real.pi)]
  · linarith [mul_le_mul_of_nonneg_left h₁ hb]

include hs in
theorem leading_integrand :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t →
      ‖heat σ t / t - leadingArea σ * t ^ (-2:ℝ)‖ ≤ K*t^(-3/2:ℝ) := by
  obtain ⟨K,hK,h⟩ := leading_finite hs
  refine ⟨K/(4*Real.pi),by positivity,fun t ht => ?_⟩
  have he : t^(-2:ℝ) = (t^2)⁻¹ := by rw [Real.rpow_neg ht.le]; norm_cast
  have hf : t^(-3/2:ℝ) = Real.sqrt t * (t^2)⁻¹ := by
    rw [← he,Real.sqrt_eq_rpow,← Real.rpow_add ht]
    norm_num
  rw [Real.norm_eq_abs,he,hf,leadingArea,
    show heat σ t / t - diskArea σ / (4*Real.pi) * (t^2)⁻¹ =
      -(diskArea σ - 4*Real.pi*t * heat σ t)/(4*Real.pi*t^2) by field_simp; ring,
    abs_div,abs_neg,abs_of_pos (by positivity : 0 < 4*Real.pi*t^2)]
  exact (div_le_div_of_nonneg_right (h t ht) (by positivity : 0 ≤ 4*Real.pi*t^2)).trans_eq
    (by ring)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## LeadingCutoff -/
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

variable {σ : ℂ → ℝ} (hs : ContDiff ℝ ∞ σ)

variable {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) {t s : ℝ}

open Asymptotics
variable {ε : ℝ}

theorem leading_integral (a : ℝ) (hε : 0 < ε) :
    (∫ t in Ioi ε, a*t^(-2:ℝ)) = a/ε := by
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hε,
    show (-2:ℝ) + 1 = -1 by norm_num,Real.rpow_neg hε.le,Real.rpow_one]
  ring

theorem error_integral (K : ℝ) (hε : 0 < ε) :
    (∫ t in Ioi ε, K*t^(-3/2:ℝ)) = 2*K*ε^(-(1/2:ℝ)) := by
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-3/2:ℝ) < -1) hε,
    show (-3/2:ℝ) + 1 = -(1/2) by norm_num]
  ring

include hs in
theorem leading_cutoff :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε →
      |cutoffLog σ ε + leadingArea σ/ε| ≤ K * ε^(-(1/2:ℝ)) := by
  obtain ⟨K,hK,h⟩ := leading_integrand hs
  refine ⟨2*K,by positivity,fun ε hε => ?_⟩
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : (-3/2:ℝ) < -1) hε
  have hj := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hε
  have he := norm_integral_le_of_norm_le
    (f := fun t => heat σ t / t - leadingArea σ * t ^ (-2:ℝ))
    (hi.const_mul K) ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => h t (hε.trans ht))
  rw [integral_sub (integral_log_time hs.continuous.continuousOn hε)
    (hj.const_mul (leadingArea σ)),leading_integral _ hε,error_integral _ hε,Real.norm_eq_abs] at he
  rw [cutoffLog,neg_add_eq_sub,abs_sub_comm]
  exact he

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## LeadingPath -/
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

variable {σ : ℂ → ℝ} (hs : ContDiff ℝ ∞ σ)

variable {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) {t s : ℝ}

open Asymptotics
variable {ε : ℝ}

def pathArea (σ q : ℂ → ℝ) := (leadingArea (line σ q 1) - leadingArea σ)/2

theorem path_area_disk (q : ℂ → ℝ) : pathArea flat q = areaChange q := by
  have he : diskArea flat = Real.pi := by
    simp [diskArea,flat,Measure.real,D]
  rw [pathArea,leadingArea,leadingArea,he,show line flat q 1 = q by funext z; simp [line,flat],
    areaChange]
  ring

theorem leading_path_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε →
      |averageHeat hs.continuous.continuousOn hq.continuous.continuousOn ε -
        pathArea σ q / ε| ≤ K*ε^(-(1/2:ℝ)) := by
  have ht : ContDiff ℝ ∞ (line σ q 1) := hs.add (contDiff_const.mul hq)
  obtain ⟨A,hA,h⟩ := leading_cutoff hs
  obtain ⟨B,hB,h'⟩ := leading_cutoff ht
  refine ⟨(A+B)/2,by positivity,fun ε hε => ?_⟩
  rcases abs_le.mp (h ε hε) with ⟨ha,hb⟩
  rcases abs_le.mp (h' ε hε) with ⟨hc,hd⟩
  have he := cutoff_formula hs.continuous.continuousOn hq.continuous.continuousOn hε
  rw [pathArea,div_right_comm,sub_div]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem leading_path_expansion :
    hasExpansion (averageHeat hs.continuous.continuousOn hq.continuous.continuousOn)
      (pathArea σ q) 0 0 (-(1/2)) := by
  obtain ⟨K,_,h⟩ := leading_path_bound hs hq
  apply IsBigO.of_bound K
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  rw [zero_div,add_zero,add_zero,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hp _)]
  exact h _ hp

include hq in
theorem leading_disk_expansion :
    hasExpansion (diskAverage hq.continuous.continuousOn) (areaChange q) 0 0 (-(1/2)) := by
  rw [← path_area_disk]
  exact leading_path_expansion (σ := flat) contDiff_const hq

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## LeadingContinuation -/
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

variable {σ : ℂ → ℝ} (hs : ContDiff ℝ ∞ σ)

variable {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) {t s : ℝ}

open Asymptotics
variable {ε : ℝ}

structure LeadingContinuation (Z F : ℂ → ℂ) (A : ℝ) : Prop where
  agrees : ∀ z : ℂ, 1 < z.re → F z = Z z
  meromorphic : MeromorphicOn F {z : ℂ | 1/2 < z.re}
  regular : ∀ z : ℂ, 1/2 < z.re → z ≠ 1 → AnalyticAt ℂ F z
  residue : Tendsto (fun z : ℂ => (z-1)*F z) (𝓝[≠] 1) (𝓝 (A : ℂ))

variable {f : ℝ → ℝ} {Z : ℂ → ℂ} {A a K : ℝ}

def leadingExtension (A : ℝ) (f : ℝ → ℝ) := regularized A 0 0 f

theorem leading_analytic (ha : 0 < a) (hc : ContinuousOn f (Ioi 0))
    (h : ∀ t : ℝ, 1 ≤ t → ‖f t‖ ≤ K * Real.exp (-t*a))
    (he : hasExpansion f A 0 0 (-(1/2))) {z : ℂ} (hz : 1/2 < z.re) :
    AnalyticAt ℂ (_root_.mellin (subtracted A 0 0 f)) z := by
  exact remainder_analytic _ _ _ ha hc h (by simpa using he.estimate :
    remainderEstimate (A:ℂ) 0 0 f (-(1/2))) (by rwa [neg_neg])

theorem leading_continuation (ha : 0 < a) (hc : ContinuousOn f (Ioi 0))
    (h : ∀ t : ℝ, 1 ≤ t → ‖f t‖ ≤ K * Real.exp (-t*a))
    (he : hasExpansion f A 0 0 (-(1/2)))
    (hm : ∀ z : ℂ, 1 < z.re → HasMellin (liftTime f) z (Z z * Complex.Gamma z)) :
    LeadingContinuation Z (leadingExtension A f) A := by
  refine ⟨fun z hz => regularized_agrees _ _ _ hz (hm z hz),
    fun _ hz => regularized_meromorphic _ _ _ (leading_analytic ha hc h he hz),?_,?_⟩
  · intro z hz hn
    refine regularized_analytic _ _ _ (leading_analytic ha hc h he hz) hn ?_
    intro eq
    rw [eq] at hz
    norm_num at hz
  · let F := fun z : ℂ => ((z-1)*_root_.mellin (subtracted A 0 0 f) z + (A:ℂ)) * (Complex.Gamma z)⁻¹
    have hf : AnalyticAt ℂ F 1 :=
      (((analyticAt_id.fun_sub analyticAt_const).fun_mul (leading_analytic ha hc h he
        (by norm_num : 1/2 < (1:ℂ).re))).fun_add analyticAt_const).fun_mul (reciprocal_analytic 1)
    have ht : Tendsto F (𝓝[≠] 1) (𝓝 (A:ℂ)) := by
      simpa only [show F 1 = (A:ℂ) by simp [F,Complex.Gamma_one]] using
        (hf.continuousAt.continuousWithinAt (s := {1}ᶜ)).tendsto
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hn : z-1 ≠ 0 := sub_ne_zero.mpr hz
    simp only [leadingExtension,regularized,finitePart,zero_div,add_zero,zero_mul,F]
    rw [← mul_assoc,mul_add,mul_div_cancel₀ _ hn]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## LeadingSpectral -/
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

variable {σ : ℂ → ℝ} (hs : ContDiff ℝ ∞ σ)

variable {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) {t s : ℝ}

open Asymptotics
variable {ε : ℝ}

include hs in
theorem leading_spectral :
    LeadingContinuation (zeta σ) (leadingExtension (leadingArea σ) (heat σ)) (leadingArea σ) := by
  obtain ⟨K,_,h⟩ := heat_large hs.continuous.continuousOn
  let hσ : ContinuousOn σ (closedBall 0 1) := hs.continuous.continuousOn
  refine leading_continuation (K := K) (minMax_pos hσ 0)
    (fun _ ht => (heat_derivative hσ ht).1.continuousAt.continuousWithinAt)
    (fun t ht => ?_) (sampling_expansion hs) (fun _ hz => heat_mellin hσ hz)
  rw [Real.norm_eq_abs,abs_of_pos (heat_positive hσ (zero_lt_one.trans_le ht))]
  exact h t ht

theorem leading_path :
    LeadingContinuation (pathZeta hs.continuous.continuousOn hq.continuous.continuousOn)
      (leadingExtension (pathArea σ q) (averageHeat hs.continuous.continuousOn
        hq.continuous.continuousOn)) (pathArea σ q) := by
  let hσ : ContinuousOn σ (closedBall 0 1) := hs.continuous.continuousOn
  let hc : ContinuousOn q (closedBall 0 1) := hq.continuous.continuousOn
  obtain ⟨_,_,ha,_,h⟩ := average_decay hσ hc
  exact leading_continuation ha (average_continuous hσ hc) h
    (leading_path_expansion hs hq) (fun _ hz => average_mellin hσ hc hz)

theorem leading_disk :
    LeadingContinuation (pathZeta flat_cont hq.continuous.continuousOn)
      (leadingExtension (areaChange q) (diskAverage hq.continuous.continuousOn)) (areaChange q) := by
  rw [← path_area_disk]
  exact leading_path (σ := flat) contDiff_const hq

include hq in
theorem leading_local :
    LeadingContinuation (localZeta hs.continuous.continuousOn q)
      (leadingExtension (probeArea σ q / (4*Real.pi)) (localHeat hs.continuous.continuousOn q))
      (probeArea σ q / (4*Real.pi)) := by
  let hσ : ContinuousOn σ (closedBall 0 1) := hs.continuous.continuousOn
  let hc : ContinuousOn q (closedBall 0 1) := hq.continuous.continuousOn
  obtain ⟨K,_,h⟩ := local_decay hσ hc
  have ht : ContinuousOn (localHeat hσ q) (Ioi 0) :=
    fun _ hp => (local_time_diff hσ hc hp).continuousAt.continuousWithinAt
  have he := sampling_local_expansion hs hq
  refine leading_continuation (minMax_pos hσ 0) ht h he ?_
  intro z hz
  let A := probeArea σ q / (4*Real.pi)
  have hr : remainderEstimate A 0 0 (localHeat hσ q) (-(1/2)) := by simpa [A] using he.estimate
  have hm := mellinConvergent_of_isBigO_rpow_exp (b := 1/2) (s := z) (minMax_pos hσ 0)
    (subtracted_local A 0 0 ht) (subtracted_large _ _ _ h) hr (by linarith)
  have hh := (hasMellin_add hm (singular_mellin A 0 0 hz).1).1
  obtain ⟨M,_,hb⟩ := probe_bounded hc
  have hl := local_mellin hσ hz (probe_meas hc) hb
  rw [local_probe hσ q,local_zeta_probe hσ q] at hl
  refine ⟨?_,hl⟩
  simpa only [subtracted,sub_add_cancel] using hh

end DiskDet.Sobolev.DirichletHeat

end
end
