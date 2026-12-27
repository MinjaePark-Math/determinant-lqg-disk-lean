import DiskDet.DiskTorus
import DiskDet.SobolevBasis
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Complex.RealDeriv
import DiskDet.SobolevInjection
import Mathlib.Analysis.Normed.Operator.Compact

/-! ## HeatMass -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

/-- Squared mass in the conformal area measure on the unit disk. -/
def mass (σ : ℂ → ℝ) (u : Test) :=
  ∫ z in D, Real.exp (2 * σ z) * (u.val z)^2

def energyForm (u : Test) := 2 * Real.pi * ‖into u‖^2

theorem energy_identity (u : Test) :
    energyForm u = ∫ z in D, fderiv ℝ u.val z 1 * fderiv ℝ u.val z 1 +
      fderiv ℝ u.val z Complex.I * fderiv ℝ u.val z Complex.I := by
  unfold energyForm
  rw [← real_inner_self_eq_norm_sq,energy,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

theorem plain_identity (u : Test) : (∫ z in D, (u.val z)^2) = ‖values u‖^2 := by
  rw [← plane_values,HarmonicMass.plane_norm_sq]

theorem values_inj : Function.Injective values := by
  intro f g h
  have he := values_ae f
  rw [h] at he
  exact Subtype.ext (Measure.eq_of_ae_eq (he.symm.trans (values_ae g))
    (smooth f).continuous (smooth g).continuous)

theorem mass_bounds {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1)) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ u, m * ‖values u‖^2 ≤ mass σ u ∧
      mass σ u ≤ M * ‖values u‖^2 := by
  let g := fun z => Real.exp (2 * σ z)
  have hg : ContinuousOn g (closedBall 0 1) := (continuousOn_const.mul hσ).rexp
  have hc := isCompact_closedBall (0 : ℂ) 1
  have hn : (closedBall (0 : ℂ) 1).Nonempty := ⟨0,mem_closedBall_self (by norm_num)⟩
  obtain ⟨x,_,hx⟩ := hc.exists_isMinOn hn hg
  obtain ⟨y,_,hy⟩ := hc.exists_isMaxOn hn hg
  refine ⟨g x,g y,Real.exp_pos _,Real.exp_pos _,fun u => ?_⟩
  have hv := ((smooth u).continuous.pow 2).continuousOn (s := closedBall (0:ℂ) 1)
  have hi : IntegrableOn (fun z => g z * (u.val z)^2) D volume := ((hg.mul hv).integrableOn_compact (μ := volume) hc).mono_set ball_subset_closedBall
  have hj : IntegrableOn (fun z => (u.val z)^2) D volume := (hv.integrableOn_compact (μ := volume) hc).mono_set ball_subset_closedBall
  rw [← plain_identity,← integral_const_mul,← integral_const_mul]
  constructor
  · exact integral_mono_ae (hj.const_mul _) hi ((ae_restrict_mem measurableSet_ball).mono
      fun z hz => mul_le_mul_of_nonneg_right (hx (ball_subset_closedBall hz)) (sq_nonneg _))
  · exact integral_mono_ae hi (hj.const_mul _) ((ae_restrict_mem measurableSet_ball).mono
      fun z hz => mul_le_mul_of_nonneg_right (hy (ball_subset_closedBall hz)) (sq_nonneg _))

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## HeatMinMax -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

abbrev Plane (k : ℕ) := (Fin (k+1) → ℝ) →ₗ[ℝ] Test

def levels (σ : ℂ → ℝ) (k : ℕ) : Set ℝ :=
  {r | ∃ F : Plane k, Function.Injective F ∧ ∀ x, energyForm (F x) ≤ r * mass σ (F x)}

/-- Dirichlet min-max values on the smooth compactly supported form core.
Index zero is the first value. -/
def minMax (σ : ℂ → ℝ) (k : ℕ) := sInf (levels σ k)

theorem test_plane (k : ℕ) : ∃ F : Plane k, Function.Injective F := by
  obtain ⟨e,h,_⟩ := exists_smooth_basis
  have he : LinearIndependent ℝ e := LinearIndependent.of_comp into h.linearIndependent
  exact ⟨_,(he.comp (fun i : Fin (k+1) => i.val) Fin.val_injective).fintypeLinearCombination_injective⟩

theorem finite_bound {k : ℕ} (F : Plane k) (hf : Function.Injective F) :
    ∃ C : ℝ, ∀ x, energyForm (F x) ≤ C * ‖values (F x)‖^2 := by
  let T := values.comp F
  let E := LinearEquiv.ofInjective T (values_inj.comp hf)
  let L := ((into.comp F).comp E.symm.toLinearMap).toContinuousLinearMap
  refine ⟨2 * Real.pi * ‖L‖^2,fun x => ?_⟩
  have hu : L (E x) = into (F x) := by
    change into (F (E.symm (E x))) = _
    rw [E.symm_apply_apply]
  rw [energyForm,← hu,mul_assoc (2 * Real.pi),← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm (E x)) 2) (by positivity)

theorem levels_nonempty {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1)) (k : ℕ) :
    (levels σ k).Nonempty := by
  obtain ⟨m,_,hm,_,h⟩ := mass_bounds hσ
  obtain ⟨F,hf⟩ := test_plane k
  obtain ⟨C,hc⟩ := finite_bound F hf
  refine ⟨|C|/m,F,hf,fun x => (hc x).trans ?_⟩
  calc
    _ ≤ |C| * ‖values (F x)‖^2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
    _ = |C|/m * (m * ‖values (F x)‖^2) := by rw [← mul_assoc,div_mul_cancel₀ _ hm.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (h (F x)).1 (by positivity)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## HeatBox -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

abbrev Square (m : ℕ) := Fin (2*m) × Fin (2*m)
abbrev Slot (m : ℕ) := Square m ⊕ Square m

def grid (m : ℕ) (v : Square m) : Freq := ![(v.1.val : ℤ)-m,(v.2.val : ℤ)-m]

def index (m : ℕ) : Slot m → Freq ⊕ Freq := Sum.map (grid m) (grid m)

theorem slot_card (m : ℕ) : Fintype.card (Slot m) = 8 * m^2 := by
  simp only [Slot,Square,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  ring

theorem low_coord {m : ℕ} {n : ℤ} (h : (n:ℝ)^2 < (m:ℝ)^2) :
    ∃ i : Fin (2*m), (i.val : ℤ)-m = n := by
  have hi : n^2 < (m:ℤ)^2 := by exact_mod_cast h
  have ha : -(m:ℤ) < n := by nlinarith
  have hb : n < (m:ℤ) := by nlinarith
  exact ⟨⟨(n + m).toNat,by omega⟩,by simp only; omega⟩

theorem low_grid {m : ℕ} {n : Freq}
    (h : torusWeight n < 1 + (m:ℝ)^2) : ∃ v, grid m v = n := by
  unfold torusWeight at h
  obtain ⟨i,hi⟩ := low_coord (m := m) (n := n 0) (by nlinarith)
  obtain ⟨j,hj⟩ := low_coord (m := m) (n := n 1) (by nlinarith)
  refine ⟨(i,j),?_⟩
  funext l
  fin_cases l
  · exact hi
  · exact hj

theorem low_slot {m : ℕ} {n : Freq ⊕ Freq}
    (h : splitWeight n < 1 + (m:ℝ)^2) : ∃ v, index m v = n := by
  cases n with
  | inl n =>
    obtain ⟨v,rfl⟩ := low_grid (m := m) (n := n) h
    exact ⟨Sum.inl v,rfl⟩
  | inr n =>
    obtain ⟨v,rfl⟩ := low_grid (m := m) (n := n) h
    exact ⟨Sum.inr v,rfl⟩

theorem box_size (k : ℕ) : ∃ m : ℕ, 8*m^2 ≤ k ∧ (k:ℝ)+1 ≤ 16 * (1 + (m:ℝ)^2) := by
  let m := Nat.sqrt (k/8)
  have hl : m^2 ≤ k/8 := by simpa only [sq] using Nat.sqrt_le (k/8)
  have hu : k/8 < (m+1)^2 := by simpa only [sq] using Nat.lt_succ_sqrt (k/8)
  have hb : k+1 ≤ 8 * (m+1)^2 := by omega
  refine ⟨m,by omega,?_⟩
  have hc : (k:ℝ)+1 ≤ 8 * ((m:ℝ)+1)^2 := by exact_mod_cast hb
  nlinarith [sq_nonneg ((m:ℝ)-1)]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## HeatGap -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

def lowMap (m : ℕ) : Test →ₗ[ℝ] (Slot m → ℝ) :=
  LinearMap.pi fun v => (splitCoeff (index m v)).toLinearMap.comp transfer

theorem nonzero_kernel {m k : ℕ} (hm : 8*m^2 ≤ k) (F : Plane k)
    (hF : Function.Injective F) : ∃ x, F x ≠ 0 ∧ lowMap m (F x) = 0 := by
  let T := (lowMap m).comp F
  have h : ¬ Function.Injective T := by
    intro hi
    have hle := LinearMap.finrank_le_finrank_of_injective hi
    simp only [Module.finrank_pi,Fintype.card_fin,slot_card] at hle
    omega
  rw [injective_iff_map_eq_zero] at h
  push Not at h
  obtain ⟨x,hx,hn⟩ := h
  exact ⟨x,fun he => hn (hF (he.trans (map_zero F).symm)),hx⟩

theorem gap {m : ℕ} {u : Test} (hu : lowMap m u = 0) :
    (1 + (m:ℝ)^2) * ‖values u‖^2 ≤
    ‖values u‖^2 + ‖values (dir 1 u)‖^2 + ‖values (dir Complex.I u)‖^2 := by
  have h := (split_parseval (transfer u)).mul_left (1+(m:ℝ)^2)
  rw [transfer_norm] at h
  apply le_of_tendsto h
  apply Eventually.of_forall
  intro s
  have hb := split_bessel _ _ (transferred_derivatives u) s
  simp only [partials,transfer_norm,if_true,one_ne_zero,if_false] at hb
  refine le_trans (Finset.sum_le_sum ?_) hb
  intro n _
  by_cases hn : splitWeight n < 1 + (m:ℝ)^2
  · obtain ⟨v,rfl⟩ := low_slot hn
    have he : splitCoeff (index m v) (transfer u) = 0 := congrFun hu v
    simp [he]
  · exact mul_le_mul_of_nonneg_right (le_of_not_gt hn) (sq_nonneg _)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## HeatGrowth -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

theorem growth {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1)) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c * ((k:ℝ)+1) ≤ minMax σ k := by
  obtain ⟨m,M,hm,hM,hv⟩ := mass_bounds hσ
  obtain ⟨C,hC,hb⟩ := sobolev_bound
  refine ⟨(2 * Real.pi)/(16 * M * C),by positivity,fun k => ?_⟩
  apply le_csInf (levels_nonempty hσ k)
  rintro r ⟨F,hF,h⟩
  obtain ⟨n,hn,hk⟩ := box_size k
  obtain ⟨x,hx,hz⟩ := nonzero_kernel hn F hF
  let u := F x
  have hu : 0 < ‖values u‖^2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
    (fun he => hx (values_inj (he.trans (map_zero values).symm))))
  have h₁ := (gap hz).trans (hb u)
  have hm' : 0 < mass σ u := (mul_pos hm hu).trans_le (hv u).1
  apply le_of_mul_le_mul_right _ hm'
  refine le_trans (mul_le_mul_of_nonneg_left (hv u).2 (by positivity)) (le_trans ?_ (h x))
  calc
    _ ≤ 2 * Real.pi / (16 * M * C) * (16 * (1 + (n:ℝ)^2)) * (M * ‖values u‖^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by positivity)) (by positivity)
    _ = (2 * Real.pi / C) * ((1 + (n:ℝ)^2) * ‖values u‖^2) := by field_simp
    _ ≤ (2 * Real.pi / C) * (C * ‖into u‖^2) :=
      mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = energyForm (F x) := by rw [← mul_assoc, div_mul_cancel₀ _ hC.ne']; rfl

theorem minMax_pos {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1)) (k : ℕ) :
    0 < minMax σ k := by
  obtain ⟨c,hc,h⟩ := growth hσ
  exact lt_of_lt_of_le (by positivity) (h k)

theorem minMax_mono {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1)) :
    Monotone (minMax σ) := by
  intro k l hkl
  have hb : BddBelow (levels σ k) := by
    refine ⟨0,?_⟩
    rintro r ⟨F,hF,h⟩
    obtain ⟨m,_,hm,_,hv⟩ := mass_bounds hσ
    let x : Fin (k+1) → ℝ := fun _ => 1
    have hx : x ≠ 0 := fun he => one_ne_zero (congrFun he 0)
    have hu : 0 < ‖values (F x)‖^2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
      (fun he => hx (hF ((values_inj (he.trans (map_zero values).symm)).trans
        (map_zero F).symm))))
    apply nonneg_of_mul_nonneg_left _ ((mul_pos hm hu).trans_le (hv _).1)
    exact le_trans (by unfold energyForm; positivity) (h x)
  refine le_csInf (levels_nonempty hσ l) ?_
  rintro r ⟨F,hF,h⟩
  let T : (Fin (k+1) → ℝ) →ₗ[ℝ] (Fin (l+1) → ℝ) :=
    LinearMap.pi fun j => if hj : j.val < k+1 then LinearMap.proj ⟨j,hj⟩ else 0
  apply csInf_le hb
  refine ⟨F.comp T,hF.comp ?_,fun x => h (T x)⟩
  intro x y he
  funext i
  have hh := congrFun he (⟨i.val,by omega⟩ : Fin (l+1))
  simpa only [T,LinearMap.pi_apply,dif_pos i.isLt,LinearMap.proj_apply] using hh

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## HeatTraceBound -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

def heat (σ : ℂ → ℝ) (t : ℝ) := ∑' k, Real.exp (-t * minMax σ k)

theorem geometric_majorant {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1)) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 < t →
      Summable (fun k => Real.exp (-t * minMax σ k)) ∧
      heat σ t ≤ 1 / (Real.exp (t*c) - 1) := by
  obtain ⟨c,hc,h⟩ := growth hσ
  refine ⟨c,hc,fun t ht => ?_⟩
  let r := Real.exp (-(t*c))
  have hr : 0 < r := Real.exp_pos _
  have hr' : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos ht hc))
  have hm (k : ℕ) : Real.exp (-t * minMax σ k) ≤ r * r^k := by
    unfold r
    rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left (h k) ht.le]
  have hg := (summable_geometric_of_lt_one hr.le hr').mul_left r
  have hs := Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hm hg
  refine ⟨hs,(hs.tsum_le_tsum hm hg).trans_eq ?_⟩
  rw [tsum_mul_left,tsum_geometric_of_lt_one hr.le hr',← div_eq_mul_inv]
  have hne : 1 < Real.exp (t*c) := Real.one_lt_exp_iff.mpr (by positivity)
  apply (div_eq_div_iff (by linarith : 1-r ≠ 0) (by linarith)).mpr
  rw [mul_sub,mul_one,one_mul,show r * Real.exp (t*c) = 1 by
    rw [show r = _ from Real.exp_neg _,inv_mul_cancel₀ (Real.exp_pos _).ne']]

theorem heat_bound {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → 0 < heat σ t ∧ heat σ t ≤ C / t := by
  obtain ⟨c,hc,h⟩ := geometric_majorant hσ
  refine ⟨1/c,by positivity,fun t ht => ?_⟩
  obtain ⟨hs,hb⟩ := h t ht
  refine ⟨hs.tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _),hb.trans ?_⟩
  rw [show 1/c/t = 1/(t*c) by ring]
  exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp (t*c)])

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## HeatZeta -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

/-- The Dirichlet series in its original half-plane. No analytic continuation
at zero is implicit in this definition. -/
def term (σ : ℂ → ℝ) (k : ℕ) (s : ℂ) := (minMax σ k : ℂ) ^ (-s)
def zeta (σ : ℂ → ℝ) (s : ℂ) := ∑' k, term σ k s

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
include hσ

theorem power_sum {a : ℝ} (ha : 1 < a) :
    Summable (fun k => (minMax σ k) ^ (-a)) := by
  obtain ⟨c,hc,h⟩ := growth hσ
  have hs : Summable (fun k : ℕ => 1 / ((k:ℝ)+1)^a) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr ha)
  refine Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (minMax_pos hσ k).le _) ?_
    (hs.mul_left (1 / c^a))
  intro k
  rw [Real.rpow_neg (minMax_pos hσ k).le,← one_div,one_div_mul_one_div,
    ← Real.mul_rpow hc.le (by positivity)]
  exact one_div_le_one_div_of_le (by positivity)
    (Real.rpow_le_rpow (by positivity) (h k) (by linarith))

theorem norm_term (s : ℂ) (k : ℕ) :
    ‖term σ k s‖ = (minMax σ k)^(-s.re) := by
  rw [term,Complex.norm_cpow_eq_rpow_re_of_pos (minMax_pos hσ k),Complex.neg_re]

theorem zeta_sum {s : ℂ} (hs : 1 < s.re) : Summable (fun k => ‖term σ k s‖) := by
  simp_rw [norm_term hσ]
  exact power_sum hσ hs

theorem zeta_absolute {s : ℂ} (hs : 1 < s.re) : Summable (fun k => term σ k s) :=
  (zeta_sum hσ hs).of_norm

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## HeatAnalytic -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
include hσ

theorem differentiable_term (k : ℕ) : Differentiable ℂ (term σ k) :=
  fun _ => differentiableAt_id.neg.const_cpow
    (Or.inl (Complex.ofReal_ne_zero.mpr (minMax_pos hσ k).ne'))

theorem zeta_holomorphic {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ (zeta σ) s ∧
    HasSum (fun k => deriv (term σ k) s) (deriv (zeta σ) s) := by
  let a := (1+s.re)/2
  let b := s.re+1
  let U := {z : ℂ | a < z.re ∧ z.re < b}
  have ha : 1 < a := by dsimp [a]; linarith
  have hb : 1 < b := by dsimp [b]; linarith
  have hu : IsOpen U := (isOpen_Ioo.preimage Complex.continuous_re)
  have hsu : s ∈ U := by change a < s.re ∧ s.re < b; dsimp [a,b]; constructor <;> linarith
  have hf (k) : DifferentiableOn ℂ (term σ k) U := (differentiable_term hσ k).differentiableOn
  let u := fun k => minMax σ k ^ (-a) + minMax σ k ^ (-b)
  have hsum : Summable u := (power_sum hσ ha).add (power_sum hσ hb)
  have hle (k : ℕ) (z : ℂ) (hz : z ∈ U) : ‖term σ k z‖ ≤ u k := by
    rw [norm_term hσ]
    have hp := minMax_pos hσ k
    rcases le_total 1 (minMax σ k) with hk | hk
    · exact le_add_of_le_of_nonneg
        (Real.rpow_le_rpow_of_exponent_le hk (neg_le_neg hz.1.le))
        (Real.rpow_nonneg hp.le _)
    · exact le_add_of_nonneg_of_le (Real.rpow_nonneg hp.le _)
        (Real.rpow_le_rpow_of_exponent_ge hp hk (neg_le_neg hz.2.le))
  exact ⟨(Complex.differentiableOn_tsum_of_summable_norm hsum hf hu hle).differentiableAt
    (hu.mem_nhds hsu),Complex.hasSum_deriv_of_summable_norm hsum hf hu hle hsu⟩

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## HeatGamma -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

def kernel (s : ℂ) (r t : ℝ) := (t : ℂ) ^ (s-1) * Complex.exp (-(r*t))

variable {r : ℝ} {s : ℂ} (hs : 0 < s.re) (hr : 0 < r)
include hs hr

theorem gamma_term :
    (∫ t in Ioi (0:ℝ), kernel s r t) = (r : ℂ) ^ (-s) * Complex.Gamma s := by
  have hn : (r:ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hr.le]
    exact Real.pi_pos.ne
  rw [Complex.cpow_neg,← Complex.inv_cpow _ _ hn,← one_div]
  exact Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hr

theorem gamma_norm :
    (∫ t in Ioi (0:ℝ), ‖kernel s r t‖) = r ^ (-s.re) * Real.Gamma s.re := by
  rw [Real.rpow_neg hr.le,← Real.inv_rpow hr.le,← one_div,
    ← Real.integral_rpow_mul_exp_neg_mul_Ioi hs hr]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change ‖kernel s r t‖ = t ^ (s.re - 1) * Real.exp (-(r*t))
  rw [kernel,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (mem_Ioi.mp ht),
    Complex.norm_exp,Complex.sub_re,Complex.one_re,Complex.neg_re,Complex.mul_re]
  simp

theorem gamma_integrable : IntegrableOn (kernel s r) (Ioi 0) := by
  have hc : ContinuousOn (kernel s r) (Ioi 0) := by
    intro t ht
    have ht' : 0 < t := ht
    have hsl : (t : ℂ) ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff,ht']
    exact ((Complex.continuous_ofReal.continuousAt.cpow continuousAt_const hsl).mul
      (Complex.continuous_exp.continuousAt.comp
        (continuousAt_const.mul Complex.continuous_ofReal.continuousAt).neg)).continuousWithinAt
  apply (integrable_norm_iff (hc.aestronglyMeasurable measurableSet_Ioi)).mp
  by_contra hn
  have h := gamma_norm hs hr
  rw [integral_undef hn] at h
  exact (mul_pos (Real.rpow_pos_of_pos hr _) (Real.Gamma_pos_of_pos hs)).ne h

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## HeatMellin -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
include hσ

theorem mellin_norm {s : ℂ} (hs : 1 < s.re) :
    Summable (fun k => ∫ t in Ioi (0:ℝ), ‖kernel s (minMax σ k) t‖) := by
  refine ((power_sum hσ hs).mul_right (Real.Gamma s.re)).congr fun k => ?_
  exact (gamma_norm (zero_lt_one.trans hs) (minMax_pos hσ k)).symm

theorem mellin {s : ℂ} (hs : 1 < s.re) :
    (∫ t in Ioi (0:ℝ), (t : ℂ) ^ (s-1) * (heat σ t : ℂ)) =
      zeta σ s * Complex.Gamma s := by
  have hp := zero_lt_one.trans hs
  have hi (k : ℕ) := gamma_integrable hp (minMax_pos hσ k)
  rw [zeta,← tsum_mul_right]
  have he (k : ℕ) : term σ k s * Complex.Gamma s =
      ∫ t in Ioi (0:ℝ), kernel s (minMax σ k) t :=
    (gamma_term hp (minMax_pos hσ k)).symm
  simp_rw [he]
  rw [integral_tsum_of_summable_integral_norm hi (mellin_norm hσ hs)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  change (t : ℂ) ^ (s-1) * (heat σ t : ℂ) = ∑' k, kernel s (minMax σ k) t
  rw [heat,Complex.ofReal_tsum,← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [kernel,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,neg_mul,mul_comm (t:ℂ)]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RecoveryHeatComparison -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

theorem nonneg_level {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
    {k : ℕ} {r : ℝ} (hr : r ∈ levels σ k) : 0 ≤ r := by
  obtain ⟨F,hF,h⟩ := hr
  obtain ⟨m,_,hm,_,hv⟩ := mass_bounds hσ
  let x : Fin (k+1) → ℝ := fun _ => 1
  have hx : x ≠ 0 := fun he => one_ne_zero (congrFun he 0)
  have hu : 0 < ‖values (F x)‖^2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
    (fun he => hx (hF ((values_inj (he.trans (map_zero values).symm)).trans
      (map_zero F).symm))))
  apply nonneg_of_mul_nonneg_left _ ((mul_pos hm hu).trans_le (hv _).1)
  exact le_trans (by unfold energyForm; positivity) (h x)

variable {σ τ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
  (hτ : ContinuousOn τ (closedBall 0 1))

include hσ hτ

theorem mass_compare {d : ℝ} (hd : ∀ z ∈ D, σ z ≤ τ z + d) (u : Test) :
    mass σ u ≤ Real.exp (2*d) * mass τ u := by
  have hi (f : ℂ → ℝ) (h : ContinuousOn f (closedBall 0 1)) :
      IntegrableOn (fun z => Real.exp (2*f z) * (u.val z)^2) D volume :=
    (((continuousOn_const.mul h).rexp.mul ((smooth u).continuous.pow 2).continuousOn).integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  rw [mass,mass,← integral_const_mul]
  apply integral_mono_ae (hi _ hσ) ((hi _ hτ).const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  rw [← mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hd z hz])) (sq_nonneg _)

theorem compare {d : ℝ} (hd : ∀ z ∈ D, σ z ≤ τ z + d) (k : ℕ) :
    minMax τ k ≤ Real.exp (2*d) * minMax σ k := by
  rw [← div_le_iff₀' (Real.exp_pos _)]
  apply le_csInf (levels_nonempty hσ k)
  intro r hr
  rw [div_le_iff₀' (Real.exp_pos _)]
  have hr' := nonneg_level hσ hr
  obtain ⟨F,hF,h⟩ := hr
  refine csInf_le (show BddBelow (levels τ k) from
    ⟨0,fun _ hs => nonneg_level hτ hs⟩) ⟨F,hF,fun x => (h x).trans ?_⟩
  rw [mul_comm (Real.exp _) r,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mass_compare hσ hτ hd _) hr'

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## HeatScaling -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

def shift (σ : ℂ → ℝ) (c : ℝ) (z : ℂ) := σ z + c

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
include hσ

theorem shifted (c : ℝ) (k : ℕ) :
    minMax (shift σ c) k = Real.exp (-(2*c)) * minMax σ k := by
  have hs : ContinuousOn (shift σ c) (closedBall 0 1) := hσ.add continuousOn_const
  apply le_antisymm
  · rw [← mul_neg]
    exact compare hσ hs (d := -c) (fun z _ => by simp [shift]) k
  · rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    exact compare hs hσ (d := c) (fun _ _ => le_rfl) k

theorem heat_shifted (c t : ℝ) :
    heat (shift σ c) t = heat σ (t * Real.exp (-(2*c))) := by
  unfold heat
  simp_rw [shifted hσ,neg_mul,mul_assoc]

theorem zeta_shifted (c : ℝ) (s : ℂ) (hs : 1 < s.re) :
    zeta (shift σ c) s = Complex.exp ((2:ℂ)*c*s) * zeta σ s := by
  have hsa : Summable (fun k => term σ k s) := zeta_absolute hσ hs
  apply HasSum.unique (zeta_absolute (σ := shift σ c) (hσ.add continuousOn_const) hs).hasSum
  apply (hsa.hasSum.mul_left (Complex.exp ((2:ℂ)*c*s))).congr_fun
  intro k
  unfold term
  rw [shifted hσ,Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg
    (Real.exp_pos _).le (minMax_pos hσ _).le]
  congr 1
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    ← Complex.ofReal_log (Real.exp_pos _).le,Real.log_exp]
  push_cast
  ring_nf

theorem heat_order {τ : ℂ → ℝ} (hτ : ContinuousOn τ (closedBall 0 1))
    (hd : ∀ z ∈ D, σ z ≤ τ z) {t : ℝ} (ht : 0 < t) : heat σ t ≤ heat τ t := by
  obtain ⟨_,_,h⟩ := geometric_majorant hσ
  obtain ⟨_,_,g⟩ := geometric_majorant hτ
  apply (h t ht).1.tsum_le_tsum _ (g t ht).1
  intro k
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ht.le)
  simpa using compare hσ hτ (d := 0) (fun z hz => by simpa using hd z hz) k

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## HeatComplex -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

def heatTerm (σ : ℂ → ℝ) (k : ℕ) (z : ℂ) :=
  Complex.exp (-z * (minMax σ k : ℂ))

def heatComplex (σ : ℂ → ℝ) (z : ℂ) := ∑' k, heatTerm σ k z

theorem real_heat (σ : ℂ → ℝ) (t : ℝ) :
    heatComplex σ t = (heat σ t : ℂ) := by
  simp [heatComplex,heatTerm,heat,Complex.ofReal_tsum]

theorem norm_heat (σ : ℂ → ℝ) (k : ℕ) (z : ℂ) :
    ‖heatTerm σ k z‖ = Real.exp (-z.re * minMax σ k) := by
  simp [heatTerm,Complex.norm_exp]

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
include hσ

theorem complex_sum {z : ℂ} (hz : 0 < z.re) :
    Summable (fun k => ‖heatTerm σ k z‖) := by
  simp_rw [norm_heat]
  obtain ⟨_,_,h⟩ := geometric_majorant hσ
  exact (h z.re hz).1

theorem complex_bound {z : ℂ} (hz : 0 < z.re) :
    ‖heatComplex σ z‖ ≤ heat σ z.re := by
  have h := norm_tsum_le_tsum_norm (complex_sum hσ hz)
  simp only [norm_heat] at h
  exact h

theorem heat_holomorphic {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (heatComplex σ) z ∧
    HasSum (fun k => -(minMax σ k : ℂ) * heatTerm σ k z)
      (deriv (heatComplex σ) z) := by
  let U := {s : ℂ | z.re/2 < s.re}
  have hu : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hzu : z ∈ U := half_lt_self hz
  have hf (k) : DifferentiableOn ℂ (heatTerm σ k) U := by unfold heatTerm; fun_prop
  obtain ⟨_,_,hg⟩ := geometric_majorant hσ
  have hs := (hg _ (half_pos hz)).1
  have hle (k : ℕ) (s : ℂ) (h : s ∈ U) :
      ‖heatTerm σ k s‖ ≤ Real.exp (-(z.re/2) * minMax σ k) := by
    rw [norm_heat]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (le_of_lt h))
      (minMax_pos hσ k).le)
  refine ⟨(Complex.differentiableOn_tsum_of_summable_norm hs hf hu hle).differentiableAt
    (hu.mem_nhds hzu),?_⟩
  apply (Complex.hasSum_deriv_of_summable_norm hs hf hu hle hzu).congr_fun
  intro k
  have h := ((hasDerivAt_id' z).neg.mul_const (minMax σ k : ℂ)).cexp
  exact Eq.trans (by simp only [heatTerm,Pi.neg_apply,neg_one_mul,mul_comm]) h.deriv.symm

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## HeatDerivative -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
include hσ

theorem heat_derivative {t : ℝ} (ht : 0 < t) :
    HasDerivAt (heat σ) (deriv (heat σ) t) t ∧
      HasSum (fun k => minMax σ k * Real.exp (-t * minMax σ k)) (-deriv (heat σ) t) := by
  obtain ⟨hd,hs⟩ := heat_holomorphic hσ (z := (t : ℂ)) ht
  have hr : HasDerivAt (heat σ) (deriv (heatComplex σ) (t : ℂ)).re t := by
    simpa only [real_heat,Complex.ofReal_re] using hd.hasDerivAt.real_of_complex
  rw [hr.deriv]
  refine ⟨hr,?_⟩
  apply (hs.mapL Complex.reCLM).neg.congr_fun
  intro k
  have he : heatTerm σ k t = (Real.exp (-t * minMax σ k) : ℂ) := by
    simp [heatTerm]
  change _ = -(- (minMax σ k : ℂ) * heatTerm σ k t).re
  rw [he,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_re,
    Complex.ofReal_im]
  ring

theorem heat_decreases {t : ℝ} (ht : 0 < t) : deriv (heat σ) t < 0 := by
  have hs := (heat_derivative hσ ht).2
  have hh := hs.summable.tsum_pos
    (fun i => (mul_pos (minMax_pos hσ i) (Real.exp_pos _)).le) 0
    (mul_pos (minMax_pos hσ 0) (Real.exp_pos _))
  rwa [hs.tsum_eq,neg_pos] at hh

theorem derivative_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → |deriv (heat σ) t| ≤ C / t^2 := by
  obtain ⟨c,hc,h⟩ := heat_bound hσ
  obtain ⟨_,_,hg⟩ := geometric_majorant hσ
  refine ⟨4*c,by positivity,fun t ht => ?_⟩
  rw [abs_of_neg (heat_decreases hσ ht)]
  have hs := (heat_derivative hσ ht).2
  have he (k : ℕ) : minMax σ k * Real.exp (-t * minMax σ k) ≤
      2/t * Real.exp (-(t/2) * minMax σ k) := by
    have hh := Real.add_one_le_exp (t/2 * minMax σ k)
    have hu : minMax σ k ≤ 2/t * Real.exp (t/2 * minMax σ k) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ ht]
      linarith
    apply le_trans (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)
    rw [mul_assoc,← Real.exp_add,show t/2 * minMax σ k + -t * minMax σ k =
      -(t/2) * minMax σ k by ring]
  rw [← hs.tsum_eq]
  refine (hs.summable.tsum_le_tsum he ((hg _ (half_pos ht)).1.mul_left (2/t))).trans ?_
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left (h _ (half_pos ht)).2 (show 0 ≤ 2/t by positivity)).trans ?_
  exact le_of_eq (by ring)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## HeatEndpoints -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
include hσ

theorem heat_large :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      heat σ t ≤ C * Real.exp (-t * minMax σ 0) := by
  obtain ⟨_,_,hg⟩ := geometric_majorant hσ
  have h1 := (hg _ one_pos).1
  obtain ⟨_,_,hb⟩ := heat_bound hσ
  refine ⟨heat σ 1 * Real.exp (minMax σ 0),mul_pos (hb _ one_pos).1 (Real.exp_pos _),?_⟩
  intro t ht
  have hp := zero_lt_one.trans_le ht
  rw [mul_assoc,← Real.exp_add,heat,heat,← tsum_mul_right]
  apply (hg _ hp).1.tsum_le_tsum _ (h1.mul_right _)
  intro k
  rw [← Real.exp_add,Real.exp_le_exp]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr
    (minMax_mono hσ (Nat.zero_le k)))]

theorem heat_small : Tendsto (heat σ) (𝓝[>] (0:ℝ)) atTop := by
  obtain ⟨_,_,hg⟩ := geometric_majorant hσ
  refine tendsto_atTop.2 fun r => ?_
  obtain ⟨n,hn⟩ := exists_nat_gt r
  have ht : Tendsto (fun t => ∑ k ∈ Finset.range n, Real.exp (-t * minMax σ k))
      (𝓝[>] (0:ℝ)) (𝓝 (n:ℝ)) := by
    have hc : Continuous (fun t => ∑ k ∈ Finset.range n, Real.exp (-t * minMax σ k)) := by
      fun_prop
    simpa using hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  filter_upwards [self_mem_nhdsWithin,ht.eventually (lt_mem_nhds hn)] with t hp he
  exact he.le.trans ((hg t hp).1.sum_le_tsum _ (fun k _ => (Real.exp_pos _).le))

theorem constant_variation {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun c => heat (shift σ c) t) (-2 * t * deriv (heat σ) t) 0 := by
  simp_rw [heat_shifted hσ]
  have hd : HasDerivAt (fun c : ℝ => t * Real.exp (-(2*c))) (-2*t) 0 := by
    simpa [mul_comm] using ((((hasDerivAt_id' (0:ℝ)).const_mul 2).neg.exp).const_mul t)
  have he : HasDerivAt (heat σ) (deriv (heat σ) t) (t * Real.exp (-(2*0))) := by
    simpa using (heat_derivative hσ ht).1
  rw [mul_comm (-2*t)]
  exact he.comp 0 hd

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ResolventTail -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace

def gram := observe.comp toL2

theorem gram_dual (x y : H0) : ⟪gram x,y⟫_ℝ = includeDual x y := rfl

theorem gram_symm (x y : H0) : ⟪gram x,y⟫_ℝ = ⟪x,gram y⟫_ℝ := by
  rw [real_inner_comm (gram y) x,gram_dual,gram_dual,includeDual_apply,includeDual_apply,real_inner_comm]

variable (b : HilbertBasis ℕ ℝ H0)

def lowSpace (n : ℕ) : Submodule ℝ H0 :=
  Submodule.span ℝ (range fun j : Fin n => gram (b j.val))

instance lowFinite (n : ℕ) : FiniteDimensional ℝ (lowSpace b n) := by
  unfold lowSpace
  exact FiniteDimensional.span_of_finite ℝ (finite_range _)

def expense (n : ℕ) := ∑' j, ‖includeDual (b (j+n))‖^2

theorem expense_limit : Tendsto (expense b) atTop (𝓝 0) :=
  tendsto_sum_nat_add (fun j => ‖includeDual (b j)‖^2)

theorem gram_tail {n : ℕ} {x : H0} (hx : x ∈ (lowSpace b n)ᗮ) :
    ‖gram x‖^2 ≤ expense b n * ‖x‖^2 := by
  let f := fun j => ⟪gram x,b j⟫_ℝ * ⟪b j,gram x⟫_ℝ
  have hs : Summable f := b.summable_inner_mul_inner _ _
  have he : (∑ j ∈ Finset.range n, f j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hz : ⟪gram (b j),x⟫_ℝ = 0 :=
      hx _ (Submodule.subset_span ⟨⟨j,Finset.mem_range.mp hj⟩,rfl⟩)
    rw [gram_symm] at hz
    simp only [f,hz,mul_zero]
  have hu : ‖gram x‖^2 = ∑' j, f (j+n) := by
    have hh := hs.sum_add_tsum_nat_add n
    rw [he,zero_add] at hh
    rw [hh,← real_inner_self_eq_norm_sq]
    exact (b.tsum_inner_mul_inner _ _).symm
  rw [hu,expense,← tsum_mul_right]
  apply ((summable_nat_add_iff n).mpr hs).tsum_le_tsum _
    (((summable_nat_add_iff n).mpr (disk_trace b b.orthonormal)).mul_right _)
  intro j
  unfold f
  rw [real_inner_comm (b (j+n)) (gram x),← gram_symm,gram_dual,← sq,← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((includeDual _).le_opNorm x) 2

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ResolventCompact -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 400000

open InnerProductSpace
variable (b : HilbertBasis ℕ ℝ H0)

theorem embedding_tail {n : ℕ} {x : H0} (hx : x ∈ (lowSpace b n)ᗮ) :
    ‖toL2 x‖ ≤ Real.sqrt (Real.sqrt (expense b n)) * ‖x‖ := by
  have hp : 0 ≤ expense b n := tsum_nonneg fun _ => sq_nonneg _
  have hg : ‖gram x‖ ≤ Real.sqrt (expense b n) * ‖x‖ := by
    rw [← Real.sqrt_sq (norm_nonneg x),← Real.sqrt_mul hp]
    exact Real.le_sqrt_of_sq_le (gram_tail b hx)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),← real_inner_self_eq_norm_sq,
    ← includeDual_apply,← gram_dual]
  refine (real_inner_le_norm _ _).trans ?_
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hg (norm_nonneg _)

def approx (n : ℕ) := toL2.comp (lowSpace b n).starProjection

theorem compact_approx (n : ℕ) : IsCompactOperator (approx b n) := by
  let V := lowSpace b n
  haveI : FiniteDimensional ℝ V := lowFinite b n
  haveI := FiniteDimensional.proper_real V
  have h : IsCompactOperator (V.orthogonalProjection) := by
    refine ⟨closedBall 0 1,isCompact_closedBall _ _,?_⟩
    exact V.orthogonalProjection.continuous.continuousAt.preimage_mem_nhds
      (by rw [map_zero]; exact closedBall_mem_nhds _ one_pos)
  exact (h.clm_comp V.subtypeL).clm_comp toL2

theorem op_limit {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : ℕ → X →L[ℝ] Y) (U : X →L[ℝ] Y) (c : ℕ → ℝ)
    (hc : Tendsto c atTop (𝓝 0)) (hn : ∀ n, 0 ≤ c n)
    (he : ∀ n x, ‖U x - T n x‖ ≤ c n * ‖x‖) :
    Tendsto T atTop (𝓝 U) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [hc.eventually (gt_mem_nhds hε)] with n hh
  rw [dist_comm,dist_eq_norm]
  exact lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (hn n) (he n)) hh

theorem approx_limit : Tendsto (approx b) atTop (𝓝 toL2) := by
  have ht := (expense_limit b).sqrt.sqrt.mul_const 2
  simp only [Real.sqrt_zero,zero_mul] at ht
  refine op_limit _ _ _ ht (fun _ => by positivity) ?_
  intro n x
  rw [approx,ContinuousLinearMap.comp_apply,← map_sub,mul_assoc]
  refine (embedding_tail b (Submodule.sub_starProjection_mem_orthogonal
    (K := lowSpace b n) x)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl ((lowSpace b n).norm_starProjection_apply_le x))

theorem compact_embedding : IsCompactOperator toL2 := by
  obtain ⟨_,e,_⟩ := exists_smooth_hilbertBasis
  exact isCompactOperator_of_tendsto (approx_limit e) (Eventually.of_forall (compact_approx e))

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ResolventDensity -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open Classical

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))

def densityRoot (σ : ℂ → ℝ) (z : ℂ) :=
  if z ∈ closedBall (0:ℂ) 1 then Real.exp (σ z) else 1

theorem root_pos (σ : ℂ → ℝ) (z : ℂ) : 0 < densityRoot σ z := by
  unfold densityRoot
  split <;> positivity

include hσ in
theorem root_meas : Measurable (densityRoot σ) := by
  exact hσ.rexp.measurable_piecewise continuousOn_const measurableSet_closedBall

include hσ in
theorem root_bound : ∃ M, ∀ z, ‖densityRoot σ z‖ ≤ M := by
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall (0:ℂ) 1).exists_isMaxOn
    (show (closedBall (0:ℂ) 1).Nonempty from ⟨0,mem_closedBall_self (by norm_num)⟩) hσ
  refine ⟨max (Real.exp (σ x)) 1,fun z => ?_⟩
  rw [Real.norm_eq_abs,abs_of_pos (root_pos _ _),densityRoot]
  split
  · exact le_max_of_le_left (Real.exp_le_exp.mpr (hx ‹_›))
  · exact le_max_right _ _

include hσ in
theorem product_mem (u : Plain) : MemLp (fun z => densityRoot σ z * u z) 2 volume := by
  obtain ⟨M,hM⟩ := root_bound hσ
  apply (Lp.memLp u).of_le_mul ((root_meas hσ).aestronglyMeasurable.mul
    (Lp.memLp u).1) (c := M)
  exact ae_of_all _ fun z => by rw [Pi.mul_apply,norm_mul]; exact mul_le_mul_of_nonneg_right (hM z) (norm_nonneg _)

end DiskDet.Sobolev.DirichletHeat

end
end
