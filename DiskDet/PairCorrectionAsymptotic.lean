import DiskDet.QuarticPairBarrier

/-! ## QuarticPairCauchy -/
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

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {t s C K : ℝ}

variable {T : ℝ}

variable {a : ℕ → ℝ → Plain} {b : ℕ → Plain}

variable {r : ℕ → ℝ → Plain} {v : ℕ → Plain}

theorem pair_bound (S : Finset ℕ) (v w : ℕ → Plain) (h : ℕ → ℝ)
    (hh : ∀ i, |h i| ≤ 1)
    (hv : ∑ i ∈ S, ‖v i‖^2 ≤ C) (hw : ∑ i ∈ S, ‖w i‖^2 ≤ K) :
    |∑ i ∈ S, h i * ⟪v i,w i⟫_ℝ| ≤ Real.sqrt C * Real.sqrt K := by
  have hc : 0 ≤ C := (Finset.sum_nonneg (fun _ _ => sq_nonneg _)).trans hv
  have hk : 0 ≤ K := (Finset.sum_nonneg (fun _ _ => sq_nonneg _)).trans hw
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ i ∈ S, ‖v i‖*‖w i‖) ?_ ?_)
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hh i)).trans (abs_real_inner_le_norm _ _)
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hc,Real.sq_sqrt hk]
    exact (Finset.sum_mul_sq_le_sq_mul_sq S (fun i => ‖v i‖) (fun i => ‖w i‖)).trans
      (mul_le_mul hv hw (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hc)

include hσ in
theorem quartic_weight_le (hs : s ∈ Ioo 0 t) (i : ℕ) :
    |Real.exp (-(t^4-s^4)*minMax σ i)| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sub_nonneg.mpr (pow_le_pow_left₀ hs.1.le hs.2.le 4)))
    (minMax_pos hσ i).le

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## QuarticPairDerivative -/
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

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {t s C K : ℝ}

variable {T : ℝ}

variable {a : ℕ → ℝ → Plain} {b : ℕ → Plain}

variable {r : ℕ → ℝ → Plain} {v : ℕ → Plain}

theorem time_control {f : ℝ → ℝ} {B : ℝ} (ht : 0 < t)
    (hb : Tendsto f (𝓝[>] 0) (𝓝 B)) (hc : ContinuousOn f (Ioc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, ∃ d, HasDerivAt f d s ∧ |d| ≤ K) :
    |f t - B| ≤ t*K := by
  have he := time_barrier (K := K) ht hb.neg hc.neg (fun s hs => by
    obtain ⟨d,hh,h⟩ := hd s hs
    exact ⟨_,hh.neg,(neg_le_abs d).trans h⟩)
  refine abs_le.mpr ⟨by linarith, time_barrier ht hb hc ?_⟩
  intro s hs
  obtain ⟨d,hh,h⟩ := hd s hs
  exact ⟨d,hh,(le_abs_self _).trans h⟩

theorem quartic_pair_deriv {u : ℝ → Plain} {x y : Plain} {c : ℝ}
    (h : HasDerivAt u (x - (4*s^3*c) • u s) s) :
    HasDerivAt (fun z => Real.exp (-(t^4-z^4)*c) * ⟪y,u z⟫_ℝ)
      (Real.exp (-(t^4-s^4)*c) * ⟪y,x⟫_ℝ) s := by
  apply quartic_derivative
  simpa only [inner_zero_left,inner_sub_right,real_inner_smul_right,add_zero] using
    (hasDerivAt_const s y).inner ℝ h

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## QuarticPairEstimate -/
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

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {t s C K : ℝ}

variable {T : ℝ}

variable {a : ℕ → ℝ → Plain} {b : ℕ → Plain}

variable {r : ℕ → ℝ → Plain} {v : ℕ → Plain}

include hσ in
theorem quartic_pair (ht : 0 < t) (S : Finset ℕ)
    (hb : ∀ i, Tendsto (a i) (𝓝[>] 0) (𝓝 (b i)))
    (hc : ∀ i, ContinuousOn (a i) (Ioc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, ∃ r : ℕ → Plain, (∀ i, HasDerivAt (a i)
      (r i - (4*s^3*minMax σ i) • a i s) s) ∧ ∑ i ∈ S, ‖r i‖^2 ≤ K)
    (hv : ∑ i ∈ S, ‖v i‖^2 ≤ C) :
    |∑ i ∈ S, ⟪v i,a i t - Real.exp (-(t^4)*minMax σ i) • b i⟫_ℝ| ≤
      t * (Real.sqrt C * Real.sqrt K) := by
  let F := fun i z => Real.exp (-(t^4-z^4)*minMax σ i) * ⟪v i,a i z⟫_ℝ
  have h₀ : Tendsto (fun z => ∑ i ∈ S, F i z) (𝓝[>] 0)
      (𝓝 (∑ i ∈ S, Real.exp (-(t^4)*minMax σ i) * ⟪v i,b i⟫_ℝ)) := by
    apply tendsto_finset_sum
    intro i _
    have hf : Continuous (fun z : ℝ => Real.exp (-(t^4-z^4)*minMax σ i)) := by fun_prop
    simpa only [zero_pow (by decide : (4:ℕ) ≠ 0),sub_zero] using
      ((hf.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto.mul
        ((tendsto_const_nhds (x := v i)).inner (hb i)))
  have h₁ : ContinuousOn (fun z => ∑ i ∈ S, F i z) (Ioc 0 t) :=
    continuousOn_finset_sum _ fun i _ => ContinuousOn.mul (by fun_prop)
      (continuousOn_const.inner (hc i))
  have h₂ : ∀ s ∈ Ioo 0 t, ∃ d, HasDerivAt (fun z => ∑ i ∈ S, F i z) d s ∧
      |d| ≤ Real.sqrt C * Real.sqrt K := by
    intro s hs
    obtain ⟨w,hw,hk⟩ := hd s hs
    exact ⟨_,HasDerivAt.fun_sum (A := F) (fun i _ => quartic_pair_deriv (t := t) (y := v i) (hw i)),
      pair_bound S v w _ (quartic_weight_le hσ hs) hv hk⟩
  simp only [inner_sub_right,real_inner_smul_right,Finset.sum_sub_distrib]
  simpa only [F,sub_self,neg_zero,zero_mul,Real.exp_zero,one_mul] using time_control ht h₀ h₁ h₂

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## QuarticPairTrace -/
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

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {t s C K : ℝ}

variable {T : ℝ}

variable {a : ℕ → ℝ → Plain} {b : ℕ → Plain}

variable {r : ℕ → ℝ → Plain} {v : ℕ → Plain}

def fusedRow (t : ℝ) (i : ℕ) := Real.exp (-t * minMax σ i) • areaMode hσ i

def pairTrace (v w : ℕ → Plain) := ∑' i, ⟪v i,w i⟫_ℝ

include hσ in
theorem fused_estimate (ht : 0 < t) (S : Finset ℕ) :
    ∑ i ∈ S, ‖fusedRow hσ t i‖^2 ≤ heat σ t := by
  simpa only [fusedRow,norm_smul,(area_orthonormal hσ).norm_eq_one,mul_one,
    Real.norm_of_nonneg (Real.exp_pos _).le] using heat_square hσ ht S

theorem pairTrace_bound {w : ℕ → Plain} (hv : ∀ S : Finset ℕ, ∑ i ∈ S, ‖v i‖^2 ≤ C)
    (hw : ∀ S : Finset ℕ, ∑ i ∈ S, ‖w i‖^2 ≤ K) :
    Summable (fun i => ⟪v i,w i⟫_ℝ) ∧ |pairTrace v w| ≤ Real.sqrt C * Real.sqrt K := by
  apply summable_of_abs_sums
  intro S
  simpa only [one_mul] using pair_bound S v w (fun _ => 1) (by simp) (hv S) (hw S)

theorem fused_pair (ht : 0 < t) (hw : ∀ S : Finset ℕ, ∑ i ∈ S, ‖v i‖^2 ≤ C) :
    Summable (fun i => ⟪fusedRow hσ t i,v i⟫_ℝ) ∧
      |pairTrace (fusedRow hσ t) v| ≤ Real.sqrt (heat σ t) * Real.sqrt C :=
  pairTrace_bound (fused_estimate hσ ht) hw

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## QuarticPairDifference -/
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

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {t s C K : ℝ}

variable {T : ℝ}

variable {a : ℕ → ℝ → Plain} {b : ℕ → Plain}

variable {r : ℕ → ℝ → Plain} {v : ℕ → Plain}

include hσ in
theorem quartic_pair_difference (ht : 0 < t)
    (hb : ∀ i, Tendsto (a i) (𝓝[>] 0) (𝓝 (areaMode hσ i)))
    (hc : ∀ i, ContinuousOn (a i) (Ioc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, ∃ r : ℕ → Plain, (∀ i, HasDerivAt (a i)
      (r i - (4*s^3*minMax σ i) • a i s) s) ∧ ∀ S : Finset ℕ, ∑ i ∈ S, ‖r i‖^2 ≤ K)
    (hv : ∀ S : Finset ℕ, ∑ i ∈ S, ‖v i‖^2 ≤ C) :
    |pairTrace (fun i => a i t) v - pairTrace (fusedRow hσ (t^4)) v| ≤
      t * (Real.sqrt C * Real.sqrt K) := by
  have he : ∀ S : Finset ℕ, |∑ i ∈ S,
      (⟪a i t,v i⟫_ℝ - ⟪fusedRow hσ (t^4) i,v i⟫_ℝ)| ≤ t * (Real.sqrt C * Real.sqrt K) := by
    intro S
    simp_rw [← inner_sub_left,real_inner_comm (v _) _]
    refine quartic_pair hσ ht S hb hc ?_ (hv S)
    intro s hs
    obtain ⟨w,h,hk⟩ := hd s hs
    exact ⟨w,h,hk S⟩
  obtain ⟨ha,hh⟩ := summable_of_abs_sums he
  have hf := (fused_pair hσ (show 0 < t^4 by positivity) hv).1
  have hg : Summable (fun i => ⟪a i t,v i⟫_ℝ) := by simpa only [sub_add_cancel] using ha.add hf
  rw [pairTrace,pairTrace,← hg.tsum_sub hf]
  exact hh

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## QuarticPairUnit -/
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

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {t s C K : ℝ}

variable {T : ℝ}

variable {a : ℕ → ℝ → Plain} {b : ℕ → Plain}

variable {r : ℕ → ℝ → Plain} {v : ℕ → Plain}

theorem probe_one (i : ℕ) :
    probeMode hσ (q := fun _ => 1) continuousOn_const i = areaMode hσ i := by
  apply Lp.ext
  filter_upwards [probeMode_ae hσ (q := fun _ => 1) continuousOn_const i,
    (disk_support hσ _).mp (area_mem hσ i)] with y he hv
  rw [he]
  by_cases hy : y ∈ D
  · rw [diskProbe,Set.indicator_of_mem (ball_subset_closedBall hy),one_mul]
  · rw [hv hy,mul_zero]

def residualRoot (t s : ℝ) := Real.sqrt (Real.sqrt (t^4-s^4))

theorem residualRoot_pow (hs : s ∈ Ioo 0 t) : residualRoot t s ^ 4 = t^4-s^4 := by
  have h : 0 ≤ t^4-s^4 := sub_nonneg.mpr (pow_le_pow_left₀ hs.1.le hs.2.le 4)
  rw [residualRoot,show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt h]

theorem residualRoot_mem (hs : s ∈ Ioo 0 t) : residualRoot t s ∈ Ioo 0 t := by
  have ht := hs.1.trans hs.2
  have hu : 0 < t^4-s^4 := sub_pos.mpr (pow_lt_pow_left₀ hs.2 hs.1.le (by decide))
  refine ⟨by unfold residualRoot; positivity,?_⟩
  by_contra! h
  have he := pow_le_pow_left₀ ht.le h 4
  rw [residualRoot_pow hs] at he
  linarith [pow_pos hs.1 4]

theorem residualRoot_cont (t : ℝ) : Continuous (residualRoot t) := by
  unfold residualRoot
  fun_prop

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## QuarticPairOptical -/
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

open HarmonicMass
variable {T s t K : ℝ}

open scoped Real
open Asymptotics

variable {w q σ : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) (hq : ContDiff ℝ ∞ q)
variable (hp : ∀ x ∈ closedBall (0:ℂ) 1, 0 < w x)
variable {x y z : ℂ} {b : ℝ}

variable {M : ℝ}

variable (hs : ContDiff ℝ ∞ σ) (h : OpticalBounds (metricRoot σ) M)
variable (hk : ∀ z ∈ D, ‖q z‖ ≤ K)

local notation "Rσ" => hs.continuous.continuousOn
local notation "Rq" => hq.continuous.continuousOn
local notation "Gσ" => opticalImage (metricRoot σ) q
local notation "Sσ" => optical_slices (metricRoot_smooth hs) hq

local notation "UnitRow" => opticalRow (q := fun _ => 1) contDiff_const hs

include h
theorem unit_origin (i : ℕ) :
    Tendsto (UnitRow i) (𝓝[>] 0) (𝓝 (areaMode Rσ i)) := by
  rw [← probe_one Rσ]
  exact optical_initial contDiff_const hs h (K := 1) (by simp) i

theorem optical_pair_error (hu : t ∈ Ioo (0:ℝ) 1) (hv : s ∈ Ioo (0:ℝ) t)
    {v : ℕ → Plain} (hV : ∀ S : Finset ℕ, ∑ i ∈ S, ‖v i‖^2 ≤ K) :
    |pairTrace (fun i => UnitRow i (residualRoot t s)) v -
      pairTrace (fusedRow Rσ (t^4-s^4)) v| ≤
      t * (Real.sqrt K * Real.sqrt (opticalBudget M 1)) := by
  have hd := residualRoot_mem hv
  have he : residualRoot t s ∈ Ioo (0:ℝ) 1 := ⟨hd.1,hd.2.trans hu.2⟩
  rw [← residualRoot_pow hv]
  refine (quartic_pair_difference Rσ hd.1 (unit_origin hs h) ?_ ?_ hV).trans
    (mul_le_mul_of_nonneg_right hd.2.le
      (by positivity : 0 ≤ Real.sqrt K * Real.sqrt (opticalBudget M 1)))
  · exact fun i u h' => (opticalRow_derivative contDiff_const hs
      ⟨h'.1,h'.2.trans_lt he.2⟩ i).continuousAt.continuousWithinAt
  · intro u hv'
    have hh : u ∈ Ioo (0:ℝ) 1 := ⟨hv'.1,hv'.2.trans he.2⟩
    exact ⟨_,opticalRow_derivative contDiff_const hs hh,
      opticalForce_bound contDiff_const hs h (K := 1) (by simp) hh⟩

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PairIntegralBound -/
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

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {t s C K : ℝ}

variable {T : ℝ}

variable {a : ℕ → ℝ → Plain} {b : ℕ → Plain}

variable {r : ℕ → ℝ → Plain} {v : ℕ → Plain}

variable {F : ℝ → ℝ} {g : ℝ → ℝ}

theorem gap_integrable (ht : 0 < t) (K : ℝ) :
    IntegrableOn (fun s => K / Real.sqrt (t-s)) (Ioo 0 t) := by
  have hf : IntervalIntegrable (fun s : ℝ => s^(-(1/2:ℝ))) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mpr
      ((intervalIntegral.integrableOn_Ioo_rpow_iff ht).mpr (by norm_num))
  have he : IntervalIntegrable (fun s : ℝ => (t-s)^(-(1/2:ℝ))) volume 0 t := by
    simpa only [sub_zero,sub_self] using (hf.comp_sub_left t).symm
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp he
  refine (hi.const_mul K).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.rpow_neg (sub_nonneg.mpr hs.2.le),← Real.sqrt_eq_rpow,div_eq_mul_inv]

theorem gap_measurable (hd : ∀ s ∈ Ioo 0 t, HasDerivAt F (g s) s) :
    AEStronglyMeasurable g (volume.restrict (Ioo 0 t)) := by
  apply (stronglyMeasurable_deriv F).aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact (hd s hs).deriv

theorem gap_primitive (ht : 0 < t) (hd : ∀ s ∈ Ioo 0 t, HasDerivAt F (g s) s)
    (hk : ∀ s ∈ Ioo 0 t, ‖g s‖ ≤ K / Real.sqrt (t-s))
    {A B : ℝ} (ha : Tendsto F (𝓝[>] 0) (𝓝 A)) (hb : Tendsto F (𝓝[<] t) (𝓝 B)) :
    (∫ s in Ioo 0 t, g s) = B-A := by
  have hi := (gap_integrable ht K).mono' (gap_measurable hd)
    ((ae_restrict_mem measurableSet_Ioo).mono hk)
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le ht.le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht hd
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mpr hi) ha hb

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PairIntegralPiece -/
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

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {t s C K : ℝ}

variable {T : ℝ}

variable {a : ℕ → ℝ → Plain} {b : ℕ → Plain}

variable {r : ℕ → ℝ → Plain} {v : ℕ → Plain}

def tracePiece (a : ℕ → ℝ → Plain) (t : ℝ) (S : Finset ℕ) (s : ℝ) :=
  ∑ i ∈ S, ⟪fusedRow hσ (t^4-s^4) i,a i s⟫_ℝ

theorem tracePiece_derivative (S : Finset ℕ)
    (hd : ∀ i, HasDerivAt (a i) (r i s - (4*s^3*minMax σ i) • a i s) s) :
    HasDerivAt (tracePiece hσ a t S) (tracePiece hσ r t S s) s := by
  unfold tracePiece
  simp only [fusedRow,real_inner_smul_left]
  exact HasDerivAt.fun_sum (A := fun i z =>
    Real.exp (-(t^4-z^4)*minMax σ i)*⟪areaMode hσ i,a i z⟫_ℝ)
    (fun i _ => quartic_pair_deriv (hd i))

theorem tracePiece_bound (hC : 0 < C) (h : ∀ t, 0 < t → heat σ t ≤ C/t)
    (S : Finset ℕ) (hs : s ∈ Ioo 0 t) (hk : ∑ i ∈ S, ‖r i s‖^2 ≤ K) :
    ‖tracePiece hσ r t S s‖ ≤ (Real.sqrt C * Real.sqrt K / Real.sqrt (t^3)) / Real.sqrt (t-s) := by
  simp only [tracePiece,fusedRow,real_inner_smul_left,Real.norm_eq_abs]
  exact quartic_weight hσ hC h hs S _ ((row_residual (fun i => r i s) (areaMode hσ)
    (fun i => ((area_orthonormal hσ).norm_eq_one i).le) S).trans hk)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PairIntegralEndpoints -/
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

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {t s C K : ℝ}

variable {T : ℝ}

variable {a : ℕ → ℝ → Plain} {b : ℕ → Plain}

variable {r : ℕ → ℝ → Plain} {v : ℕ → Plain}

theorem tracePiece_initial (S : Finset ℕ)
    (hb : ∀ i, Tendsto (a i) (𝓝[>] 0) (𝓝 (b i))) :
    Tendsto (tracePiece hσ a t S) (𝓝[>] 0)
      (𝓝 (∑ i ∈ S, Real.exp (-(t^4)*minMax σ i) * ⟪areaMode hσ i,b i⟫_ℝ)) := by
  unfold tracePiece
  simp only [fusedRow,real_inner_smul_left]
  apply tendsto_finset_sum
  intro i _
  have hf : Continuous (fun z : ℝ => Real.exp (-(t^4-z^4)*minMax σ i)) := by fun_prop
  simpa only [zero_pow (by decide : (4:ℕ) ≠ 0),sub_zero] using
    ((hf.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto.mul
      ((tendsto_const_nhds (x := areaMode hσ i)).inner (hb i)))

theorem tracePiece_final (S : Finset ℕ) (hc : ∀ i, ContinuousAt (a i) t) :
    Tendsto (tracePiece hσ a t S) (𝓝[<] t)
      (𝓝 (∑ i ∈ S, ⟪areaMode hσ i,a i t⟫_ℝ)) := by
  unfold tracePiece
  simp only [fusedRow,real_inner_smul_left]
  apply tendsto_finset_sum
  intro i _
  have hf : Continuous (fun z : ℝ => Real.exp (-(t^4-z^4)*minMax σ i)) := by fun_prop
  simpa only [sub_self,neg_zero,zero_mul,Real.exp_zero,one_mul] using
    (((hf.continuousAt.mul (continuousAt_const.inner (hc i))) :
      ContinuousAt (fun z => Real.exp (-(t^4-z^4)*minMax σ i)*⟪areaMode hσ i,a i z⟫_ℝ) t
      ).continuousWithinAt (s := Iio t)).tendsto

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PairIntegralLimit -/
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

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {t s C K : ℝ}

variable {T : ℝ}

variable {a : ℕ → ℝ → Plain} {b : ℕ → Plain}

variable {r : ℕ → ℝ → Plain} {v : ℕ → Plain}

variable (hC : 0 < C) (h : ∀ t, 0 < t → heat σ t ≤ C/t) (ht : 0 < t)
variable (hd : ∀ s ∈ Ioo 0 t, ∀ i, HasDerivAt (a i)
    (r i s - (4*s^3*minMax σ i) • a i s) s)
variable (hk : ∀ s ∈ Ioo 0 t, ∀ S : Finset ℕ, ∑ i ∈ S, ‖r i s‖^2 ≤ K)

def spectralPair (r : ℕ → ℝ → Plain) (t s : ℝ) :=
  pairTrace (fusedRow hσ (t^4-s^4)) (fun i => r i s)

include hk in
theorem tracePiece_limit (hs : s ∈ Ioo 0 t) :
    Tendsto (fun S => tracePiece hσ r t S s) atTop (𝓝 (spectralPair hσ r t s)) :=
  (fused_pair hσ (sub_pos.mpr (pow_lt_pow_left₀ hs.2 hs.1.le (by decide))) (hk s hs)).1.hasSum

include hC h ht hd hk in
theorem spectralPair_dominated :
    IntegrableOn (spectralPair hσ r t) (Ioo 0 t) ∧
    Tendsto (fun S => ∫ s in Ioo 0 t, tracePiece hσ r t S s) atTop
      (𝓝 (∫ s in Ioo 0 t, spectralPair hσ r t s)) := by
  let L := Real.sqrt C * Real.sqrt K / Real.sqrt (t^3)
  have hm (S : Finset ℕ) : AEStronglyMeasurable (tracePiece hσ r t S)
      (volume.restrict (Ioo 0 t)) :=
    gap_measurable (F := tracePiece hσ a t S) (fun s hs => tracePiece_derivative hσ S (hd s hs))
  have hb (S : Finset ℕ) : ∀ᵐ s ∂volume.restrict (Ioo 0 t),
      ‖tracePiece hσ r t S s‖ ≤ L / Real.sqrt (t-s) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun s hs => tracePiece_bound hσ hC h S hs (hk s hs S)
  have hl : ∀ᵐ s ∂volume.restrict (Ioo 0 t), Tendsto
      (fun S => tracePiece hσ r t S s) atTop (𝓝 (spectralPair hσ r t s)) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hs => tracePiece_limit hσ hk hs
  refine ⟨(gap_integrable ht L).mono' (aestronglyMeasurable_of_tendsto_ae atTop hm hl) ?_,
    tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hm)
      (Eventually.of_forall hb) (gap_integrable ht L) hl⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact le_of_tendsto (tracePiece_limit hσ hk hs).norm (Eventually.of_forall
    (fun S => tracePiece_bound hσ hC h S hs (hk s hs S)))

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PairIntegralEquality -/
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

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {t s C K : ℝ}

variable {T : ℝ}

variable {a : ℕ → ℝ → Plain} {b : ℕ → Plain}

variable {r : ℕ → ℝ → Plain} {v : ℕ → Plain}

variable (hC : 0 < C) (h : ∀ t, 0 < t → heat σ t ≤ C/t) (ht : 0 < t)
variable (hd : ∀ s ∈ Ioo 0 t, ∀ i, HasDerivAt (a i)
    (r i s - (4*s^3*minMax σ i) • a i s) s)
variable (hk : ∀ s ∈ Ioo 0 t, ∀ S : Finset ℕ, ∑ i ∈ S, ‖r i s‖^2 ≤ K)

include hC h ht hd hk
theorem tracePiece_integral (hb : ∀ i, Tendsto (a i) (𝓝[>] 0) (𝓝 (b i)))
    (hc : ∀ i, ContinuousAt (a i) t) (S : Finset ℕ) :
    (∫ s in Ioo 0 t, tracePiece hσ r t S s) =
      (∑ i ∈ S, ⟪areaMode hσ i,a i t⟫_ℝ) -
        ∑ i ∈ S, Real.exp (-(t^4)*minMax σ i) * ⟪areaMode hσ i,b i⟫_ℝ :=
  gap_primitive ht (fun s hs => tracePiece_derivative hσ S (hd s hs))
    (fun s hs => tracePiece_bound hσ hC h S hs (hk s hs S))
    (tracePiece_initial hσ S hb) (tracePiece_final hσ S hc)

theorem spectralPair_integral (hb : ∀ i, Tendsto (a i) (𝓝[>] 0) (𝓝 (b i)))
    (hc : ∀ i, ContinuousAt (a i) t) (ha : Summable (fun i => ‖a i t‖))
    (he : HasSum (fun i => Real.exp (-(t^4)*minMax σ i) * ⟪areaMode hσ i,b i⟫_ℝ) T) :
    (∫ s in Ioo 0 t, spectralPair hσ r t s) = rowTrace hσ (fun i => a i t) - T := by
  have hf : Summable (fun i => ⟪areaMode hσ i,a i t⟫_ℝ) := by
    refine ha.of_norm_bounded fun i => ?_
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans_eq (by rw [(area_orthonormal hσ).norm_eq_one,one_mul])
  refine tendsto_nhds_unique (spectralPair_dominated hσ hC h ht hd hk).2 ?_
  simp_rw [tracePiece_integral hσ hC h ht hd hk hb hc,← Finset.sum_sub_distrib]
  exact hf.hasSum.sub he

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PairIntegralOptical -/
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

open HarmonicMass
variable {T s t K : ℝ}

open scoped Real
open Asymptotics

variable {w q σ : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) (hq : ContDiff ℝ ∞ q)
variable (hp : ∀ x ∈ closedBall (0:ℂ) 1, 0 < w x)
variable {x y z : ℂ} {b : ℝ}

variable {M : ℝ}

variable (hs : ContDiff ℝ ∞ σ) (h : OpticalBounds (metricRoot σ) M)
variable (hk : ∀ z ∈ D, ‖q z‖ ≤ K)

local notation "Rσ" => hs.continuous.continuousOn
local notation "Rq" => hq.continuous.continuousOn
local notation "Gσ" => opticalImage (metricRoot σ) q
local notation "Sσ" => optical_slices (metricRoot_smooth hs) hq

include hk h
theorem optical_summable (hu : t ∈ Ioo (0:ℝ) 1) :
    Summable (fun i => ‖opticalRow hq hs i t‖) := by
  obtain ⟨C,hC,hc⟩ := heat_bound Rσ
  have hd (i : ℕ) : ContinuousOn (opticalRow hq hs i) (Ioc 0 t) := fun u hv =>
    (opticalRow_derivative hq hs ⟨hv.1,hv.2.trans_lt hu.2⟩ i).continuousAt.continuousWithinAt
  exact (quartic_local Rσ Rq hu.1 hC (fun u hu => (hc u hu).2) (optical_initial hq hs h hk) hd
    (K := opticalBudget M K) (fun u hv => by
      have ht : u ∈ Ioo (0:ℝ) 1 := ⟨hv.1,hv.2.trans hu.2⟩
      exact ⟨fun i => opticalForce hq hs i u,opticalRow_derivative hq hs ht,
        opticalForce_bound hq hs h hk ht⟩)).1

theorem optical_spectral_integral (hu : t ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (spectralPair Rσ (opticalForce hq hs) t) (Ioo 0 t) ∧
    (∫ s in Ioo 0 t, spectralPair Rσ (opticalForce hq hs) t s) =
      kernelDiagonal (diskImage (inverseWidth σ) q) (t^4) - localHeat Rσ q (t^4) := by
  obtain ⟨C,hC,hc⟩ := heat_bound Rσ
  have hc' := fun t ht => (hc t ht).2
  have ht (s : ℝ) (h' : s ∈ Ioo 0 t) : s ∈ Ioo (0:ℝ) 1 := ⟨h'.1,h'.2.trans hu.2⟩
  have hd := fun s h' => opticalRow_derivative hq hs (ht s h')
  have hr := fun s h' => opticalForce_bound hq hs h hk (ht s h')
  have ha := optical_summable hq hs h hk hu
  have hi : rowTrace Rσ (fun i => opticalRow hq hs i t) =
      kernelDiagonal (diskImage (inverseWidth σ) q) (t^4) := by
    rw [← (symmetric_data hq hs).2]
    exact kernel_trace_integral Rσ (Sσ (t^4)).continuous ha
  rw [← hi]
  exact ⟨(spectralPair_dominated Rσ hC hc' hu.1 hd hr).1,
    spectralPair_integral Rσ hC hc' hu.1 hd hr (optical_initial hq hs h hk)
      (fun i => (opticalRow_derivative hq hs hu i).continuousAt) ha
      (probeMode_total Rσ Rq (quartic_time hu).1)⟩

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PairCorrectionMeas -/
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

open HarmonicMass
variable {T s t K : ℝ}

open scoped Real
open Asymptotics

variable {w q σ : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) (hq : ContDiff ℝ ∞ q)
variable (hp : ∀ x ∈ closedBall (0:ℂ) 1, 0 < w x)
variable {x y z : ℂ} {b : ℝ}

variable {M : ℝ}

variable (hs : ContDiff ℝ ∞ σ) (h : OpticalBounds (metricRoot σ) M)
variable (hk : ∀ z ∈ D, ‖q z‖ ≤ K)

local notation "Rσ" => hs.continuous.continuousOn
local notation "Rq" => hq.continuous.continuousOn
local notation "Gσ" => opticalImage (metricRoot σ) q
local notation "Sσ" => optical_slices (metricRoot_smooth hs) hq

local notation "UnitRow" => opticalRow (q := fun _ => 1) contDiff_const hs
local notation "Force" => opticalForce hq hs

theorem row_meas (hu : t ∈ Ioo (0:ℝ) 1) (i : ℕ) :
    AEStronglyMeasurable (opticalRow hq hs i) (volume.restrict (Ioo 0 t)) := by
  have he : ContinuousOn (opticalRow hq hs i) (Ioo 0 t) :=
    fun _ hv => (opticalRow_derivative hq hs ⟨hv.1,hv.2.trans hu.2⟩ i).continuousAt.continuousWithinAt
  exact he.aestronglyMeasurable measurableSet_Ioo

theorem force_meas (hu : t ∈ Ioo (0:ℝ) 1) (i : ℕ) :
    AEStronglyMeasurable (Force i) (volume.restrict (Ioo 0 t)) := by
  have hd : Continuous (fun s : ℝ => 4*s^3*minMax σ i) := by fun_prop
  refine ((stronglyMeasurable_deriv (opticalRow hq hs i)).aestronglyMeasurable.add
    (hd.aestronglyMeasurable.smul (row_meas hq hs hu i))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hv
  have ht : s ∈ Ioo (0:ℝ) 1 := ⟨hv.1,hv.2.trans hu.2⟩
  simp only [Pi.add_apply,(opticalRow_derivative hq hs ht i).deriv,sub_add_cancel]

theorem backward_meas (hu : t ∈ Ioo (0:ℝ) 1) (i : ℕ) :
    AEStronglyMeasurable (fun s => UnitRow i (residualRoot t s))
      (volume.restrict (Ioo 0 t)) := by
  have hh : ContinuousOn (fun s => UnitRow i (residualRoot t s)) (Ioo 0 t) := by
    intro s hv
    have hr := residualRoot_mem hv
    exact ((opticalRow_derivative contDiff_const hs ⟨hr.1,hr.2.trans hu.2⟩ i).continuousAt.comp
      (residualRoot_cont t).continuousAt).continuousWithinAt
  exact hh.aestronglyMeasurable measurableSet_Ioo

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PairCorrectionIntegral -/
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

open HarmonicMass
variable {T s t K : ℝ}

open scoped Real
open Asymptotics

variable {w q σ : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) (hq : ContDiff ℝ ∞ q)
variable (hp : ∀ x ∈ closedBall (0:ℂ) 1, 0 < w x)
variable {x y z : ℂ} {b : ℝ}

variable {M : ℝ}

variable (hs : ContDiff ℝ ∞ σ) (h : OpticalBounds (metricRoot σ) M)
variable (hk : ∀ z ∈ D, ‖q z‖ ≤ K)

local notation "Rσ" => hs.continuous.continuousOn
local notation "Rq" => hq.continuous.continuousOn
local notation "Gσ" => opticalImage (metricRoot σ) q
local notation "Sσ" => optical_slices (metricRoot_smooth hs) hq

local notation "UnitRow" => opticalRow (q := fun _ => 1) contDiff_const hs
local notation "Force" => opticalForce hq hs

def imagePair (t s : ℝ) :=
  pairTrace (fun i => UnitRow i (residualRoot t s)) (fun i => Force i s)

def pairCorrection (t : ℝ) := ∫ s in Ioo 0 t, imagePair hq hs t s

include h hk in
theorem correction_summable (hu : t ∈ Ioo (0:ℝ) 1) (hv : s ∈ Ioo (0:ℝ) t) :
    Summable (fun i => ⟪UnitRow i (residualRoot t s),Force i s⟫_ℝ) := by
  have hr := residualRoot_mem hv
  have ha := optical_summable (q := fun _ => 1) contDiff_const hs h (K := 1)
    (by simp) ⟨hr.1,hr.2.trans hu.2⟩
  refine (ha.mul_right (Real.sqrt (opticalBudget M K))).of_norm_bounded fun i => ?_
  rw [Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  apply Real.le_sqrt_of_sq_le
  simpa only [Finset.sum_singleton] using opticalForce_bound hq hs h hk ⟨hv.1,hv.2.trans hu.2⟩ {i}

include h hk in
theorem imagePair_meas (hu : t ∈ Ioo (0:ℝ) 1) :
    AEStronglyMeasurable (imagePair hq hs t) (volume.restrict (Ioo 0 t)) := by
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun (S : Finset ℕ) s =>
    ∑ i ∈ S, ⟪UnitRow i (residualRoot t s),Force i s⟫_ℝ) ?_ ?_
  · exact fun S => Finset.aestronglyMeasurable_fun_sum S
      (fun i _ => (backward_meas hs hu i).inner (force_meas hq hs hu i))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hv
    exact (correction_summable hq hs h hk hu hv).hasSum

def pairCost (M K : ℝ) := Real.sqrt (opticalBudget M K) * Real.sqrt (opticalBudget M 1)

include h hk
theorem imagePair_difference (hu : t ∈ Ioo (0:ℝ) 1) (hv : s ∈ Ioo (0:ℝ) t) :
    ‖imagePair hq hs t s - spectralPair Rσ Force t s‖ ≤ t * pairCost M K := by
  rw [Real.norm_eq_abs]
  exact optical_pair_error hs h hu hv (opticalForce_bound hq hs h hk ⟨hv.1,hv.2.trans hu.2⟩)

theorem imagePair_integrable (hu : t ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (imagePair hq hs t) (Ioo 0 t) := by
  have he := (optical_spectral_integral hq hs h hk hu).1
  have hi : IntegrableOn (fun s => imagePair hq hs t s - spectralPair Rσ Force t s) (Ioo 0 t) := by
    refine (integrableOn_const (C := t * pairCost M K) measure_Ioo_lt_top.ne).mono'
      ((imagePair_meas hq hs h hk hu).sub he.aestronglyMeasurable) ?_
    exact (ae_restrict_mem measurableSet_Ioo).mono fun _ hv =>
      imagePair_difference hq hs h hk hu hv
  exact (hi.add he).congr (ae_of_all _ fun s => sub_add_cancel _ _)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PairCorrectionError -/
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

open HarmonicMass
variable {T s t K : ℝ}

open scoped Real
open Asymptotics

variable {w q σ : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) (hq : ContDiff ℝ ∞ q)
variable (hp : ∀ x ∈ closedBall (0:ℂ) 1, 0 < w x)
variable {x y z : ℂ} {b : ℝ}

variable {M : ℝ}

variable (hs : ContDiff ℝ ∞ σ) (h : OpticalBounds (metricRoot σ) M)
variable (hk : ∀ z ∈ D, ‖q z‖ ≤ K)

local notation "Rσ" => hs.continuous.continuousOn
local notation "Rq" => hq.continuous.continuousOn
local notation "Gσ" => opticalImage (metricRoot σ) q
local notation "Sσ" => optical_slices (metricRoot_smooth hs) hq

local notation "UnitRow" => opticalRow (q := fun _ => 1) contDiff_const hs
local notation "Force" => opticalForce hq hs

include h hk
theorem correction_estimate (hu : t ∈ Ioo (0:ℝ) 1) :
    ‖localHeat Rσ q (t^4) - (kernelDiagonal (diskImage (inverseWidth σ) q) (t^4) -
      pairCorrection hq hs t)‖ ≤ pairCost M K * t^2 := by
  obtain ⟨hi,he⟩ := optical_spectral_integral hq hs h hk hu
  have ha := imagePair_integrable hq hs h hk hu
  rw [show localHeat Rσ q (t^4) - (kernelDiagonal (diskImage (inverseWidth σ) q) (t^4) -
      pairCorrection hq hs t) = pairCorrection hq hs t -
        (kernelDiagonal (diskImage (inverseWidth σ) q) (t^4) - localHeat Rσ q (t^4)) by ring,
    ← he,pairCorrection,← integral_sub ha hi]
  refine (norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top
    (fun s hv => imagePair_difference hq hs h hk hu hv)).trans_eq ?_
  rw [Real.volume_real_Ioo_of_le hu.1.le]
  ring

theorem correction_physical (hu : t ∈ Ioo (0:ℝ) 1) :
    ‖localHeat Rσ q t - (kernelDiagonal (diskImage (inverseWidth σ) q) t -
      pairCorrection hq hs (Real.sqrt (Real.sqrt t)))‖ ≤ pairCost M K * Real.sqrt t := by
  have hp := hu.1
  have hh {x : ℝ} (hx : 0 ≤ x) (h : x < 1) : Real.sqrt x < 1 := by
    nlinarith [Real.sq_sqrt hx]
  have hr : Real.sqrt (Real.sqrt t) ∈ Ioo (0:ℝ) 1 :=
    ⟨by positivity,hh (by positivity) (hh hp.le hu.2)⟩
  have hi := correction_estimate hq hs h hk hr
  rwa [show (Real.sqrt (Real.sqrt t))^4 = t by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt hp.le],
    Real.sq_sqrt (by positivity)] at hi

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PairCorrectionAsymptotic -/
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

open HarmonicMass
variable {T s t K : ℝ}

open scoped Real
open Asymptotics

variable {w q σ : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) (hq : ContDiff ℝ ∞ q)
variable (hp : ∀ x ∈ closedBall (0:ℂ) 1, 0 < w x)
variable {x y z : ℂ} {b : ℝ}

variable {M : ℝ}

variable (hs : ContDiff ℝ ∞ σ) (h : OpticalBounds (metricRoot σ) M)
variable (hk : ∀ z ∈ D, ‖q z‖ ≤ K)

local notation "Rσ" => hs.continuous.continuousOn
local notation "Rq" => hq.continuous.continuousOn
local notation "Gσ" => opticalImage (metricRoot σ) q
local notation "Sσ" => optical_slices (metricRoot_smooth hs) hq

local notation "UnitRow" => opticalRow (q := fun _ => 1) contDiff_const hs
local notation "Force" => opticalForce hq hs

def correctedImage (t : ℝ) :=
  kernelDiagonal (diskImage (inverseWidth σ) q) t - pairCorrection hq hs (Real.sqrt (Real.sqrt t))

theorem corrected_asymptotic :
    (fun t => localHeat Rσ q t - correctedImage hq hs t)
      =O[𝓝[>] 0] (fun t : ℝ => t^(1/2:ℝ)) := by
  obtain ⟨M,hM⟩ := optical_bounds_exist (metricRoot_smooth hs) (fun x _ => metricRoot_pos σ x)
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn Rq
  apply IsBigO.of_bound (pairCost M K)
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  rw [← Real.sqrt_eq_rpow,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact correction_physical hq hs hM (fun z hz => hK z (ball_subset_closedBall hz)) ht

theorem corrected_heat :
    (fun t => heat σ t - correctedImage (q := fun _ => 1) contDiff_const hs t)
      =O[𝓝[>] 0] (fun t : ℝ => t^(1/2:ℝ)) := by
  refine (corrected_asymptotic (q := fun _ => 1) contDiff_const hs).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [localHeat,one_mul,diagonal_integral Rσ (show 0 < t from ht)]

theorem corrected_expansion_iff (a b c : ℝ) :
    hasExpansion (localHeat Rσ q) a b c (1/2) ↔
      hasExpansion (correctedImage hq hs) a b c (1/2) := by
  unfold hasExpansion
  constructor
  · intro he
    exact (he.sub (corrected_asymptotic hq hs)).congr' (Eventually.of_forall fun t => by ring)
      EventuallyEq.rfl
  · intro he
    exact (he.add (corrected_asymptotic hq hs)).congr' (Eventually.of_forall fun t => by ring)
      EventuallyEq.rfl

end DiskDet.Sobolev.DirichletHeat

end
end
