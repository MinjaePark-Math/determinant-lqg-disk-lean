import DiskDet.RowKernelPair

/-! ## RowKernelTrace -/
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

open HarmonicMass Asymptotics
variable {q : ℂ → ℝ} (hq : ContinuousOn q (closedBall 0 1))
variable {T : ℝ} {G R : ℝ → ℂ → ℂ → ℝ}
variable (hG : ∀ s, Continuous (Function.uncurry (G s)))
variable (hR : ∀ s, Continuous (Function.uncurry (R s)))

def kernelDiagonal (G : ℝ → ℂ → ℂ → ℝ) (t : ℝ) := ∫ y in D, G t y y

theorem kernel_comparison (hT : 0 < T)
    (hb : ∀ i, Tendsto (fun s => kernelRow hσ (hG s) i) (𝓝[>] 0) (𝓝 (probeMode hσ hq i)))
    (hd : ∀ s ∈ Ioo 0 T, ∀ i, HasDerivAt (fun u => kernelRow hσ (hG u) i)
      (kernelRow hσ (hR s) i - minMax σ i • kernelRow hσ (hG s) i) s)
    (he : ∀ s ∈ Ioo 0 T, (∫ y in D, ∫ x in D, (R s y x)^2) ≤ K) :
    (fun t => kernelDiagonal G t - localHeat hσ q t) =O[𝓝[>] 0] (fun t : ℝ => t^(1/2:ℝ)) := by
  obtain ⟨ha,h⟩ := duhamel_asymptotic hσ hq hT hb (K := K)
    (fun s hs => ⟨_,hd s hs,fun S => (kernelRow_bessel hσ (hR s) S).trans (he s hs)⟩)
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hT)] with t ht ht'
  rw [kernel_trace_integral hσ (hG t) (ha t ⟨ht,ht'⟩)]
  rfl

theorem kernel_expansion {a b c : ℝ} (hT : 0 < T)
    (hb : ∀ i, Tendsto (fun s => kernelRow hσ (hG s) i) (𝓝[>] 0) (𝓝 (probeMode hσ hq i)))
    (hd : ∀ s ∈ Ioo 0 T, ∀ i, HasDerivAt (fun u => kernelRow hσ (hG u) i)
      (kernelRow hσ (hR s) i - minMax σ i • kernelRow hσ (hG s) i) s)
    (he : ∀ s ∈ Ioo 0 T, (∫ y in D, ∫ x in D, (R s y x)^2) ≤ K)
    (h : hasExpansion (kernelDiagonal G) a b c (1/2)) :
    hasExpansion (localHeat hσ q) a b c (1/2) := by
  have hh := kernel_comparison hσ hq hG hR hT hb hd he
  unfold hasExpansion at h ⊢
  refine (h.sub hh).congr' (Eventually.of_forall fun t => ?_) EventuallyEq.rfl
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DirichletJetBoundary -/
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
variable {g σ : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hz : ∀ z : ℂ, ‖z‖ = 1 → g z = 0)
variable {s : ℝ}

theorem radial_neighbor (z : ℂ) (h : z ∈ D) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ ‖z-w‖ ≤ slack z := by
  rw [D,mem_ball_zero_iff] at h
  by_cases he : z = 0
  · exact ⟨1,norm_one,by simp [he,slack]⟩
  let w := ‖z‖⁻¹ • z
  have hp := norm_pos_iff.mpr he
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_cancel₀ hp.ne']
  refine ⟨w,hw,?_⟩
  have hr : z-w = (‖z‖-1) • w := by
    rw [sub_smul,one_smul,show ‖z‖ • w = z from smul_inv_smul₀ hp.ne' z]
  rw [hr,norm_smul,hw,mul_one,Real.norm_eq_abs,abs_of_neg (sub_neg.mpr h),slack]
  nlinarith

include hg hz in
theorem jet_decay : ∃ B : ℝ, 0 ≤ B ∧
    (∀ z ∈ D, ‖fderiv ℝ g z‖ ≤ B) ∧ ∀ z ∈ D, ‖g z‖ ≤ B * slack z := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    (hg.continuous_fderiv (by simp)).continuousOn
  have hb := (norm_nonneg _).trans (hB 0 (mem_closedBall_self zero_le_one))
  refine ⟨B,hb,fun z h => hB z (ball_subset_closedBall h),fun z h => ?_⟩
  obtain ⟨w,hw,he⟩ := radial_neighbor z h
  have hm := (convex_closedBall (0:ℂ) (1:ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hg.differentiable (by simp) x) hB
    (show w ∈ closedBall 0 1 by simp [hw]) (ball_subset_closedBall h)
  rw [hz w hw,sub_zero] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left he hb)

def jetTest (hs : 0 < s) := localize (rimTest hs) g hg

theorem jet_core (hs : 0 < s) {z : ℂ} (h : z ∈ core s) :
    (jetTest hg hs).val =ᶠ[𝓝 z] g := by
  filter_upwards [rim_core hs h] with x hx
  change (rimTest hs).val x * g x = g x
  rw [hx,one_mul]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DirichletJetBound -/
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
variable {g σ : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hz : ∀ z : ℂ, ‖z‖ = 1 → g z = 0)
variable {s : ℝ}

theorem outer_slack {z : ℂ} (h : z ∉ core s) : slack z ≤ 2*s := by
  rw [core,mem_ball_zero_iff,Real.lt_sqrt (norm_nonneg z),not_lt] at h
  unfold slack
  linarith

include hz in
theorem jet_derivative : ∃ M : ℝ, ∀ (s : ℝ) (hs : 0 < s) (z : ℂ), z ∈ D →
    ‖fderiv ℝ (jetTest hg hs).val z‖ ≤ M := by
  obtain ⟨B,hb,hB,he⟩ := jet_decay hg hz
  obtain ⟨K,hk,hK⟩ := ramp_bound
  refine ⟨B + B*2*K,fun s hs z h => ?_⟩
  by_cases hc : z ∈ core s
  · rw [(jet_core hg hs hc).fderiv_eq]
    exact (hB z h).trans (le_add_of_nonneg_right (by positivity))
  change ‖fderiv ℝ ((rimTest hs).val * g) z‖ ≤ _
  rw [fderiv_mul ((smooth _).differentiable (by simp) z) (hg.differentiable (by simp) z)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  refine add_le_add ?_ ?_
  · simpa only [one_mul] using mul_le_mul (show ‖(rimTest hs).val z‖ ≤ 1 from rim_bound hs z)
      (hB z h) (norm_nonneg _) zero_le_one
  · have ha := (he z h).trans (mul_le_mul_of_nonneg_left (outer_slack hc) hb)
    refine (mul_le_mul ha (hK s hs z h) (norm_nonneg _) (by positivity)).trans_eq ?_
    field_simp

include hz in
theorem jet_uniform : ∃ M : ℝ, ∀ (s : ℝ) (hs : 0 < s),
    ‖into (jetTest hg hs)‖ ≤ M := by
  obtain ⟨M,hM⟩ := jet_derivative hg hz
  refine ⟨|M|,fun s hs => ?_⟩
  have h := norm_setIntegral_le_of_norm_le_const (f := squareEnergy (jetTest hg hs))
    (show volume D < ⊤ from measure_ball_lt_top) (fun z hz' => energy_point_bound _ z (hM s hs z hz'))
  rw [squareEnergy_integral,energyForm,Real.norm_eq_abs,show volume.real D = Real.pi by
    simp [Measure.real,D]] at h
  have he := (le_abs_self _).trans h
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs]
  apply le_of_mul_le_mul_left _ (show 0 < 2*Real.pi by positivity)
  exact he.trans_eq (by ring)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DirichletJetGreen -/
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
variable {g σ : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hz : ∀ z : ℂ, ‖z‖ = 1 → g z = 0)
variable {s : ℝ}

include hg in
theorem jet_lap_cont : Continuous (Δ g) := by
  have hd : Continuous (fderiv ℝ (fderiv ℝ g)) :=
    (hg.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact ((hd.clm_apply continuous_const).clm_apply continuous_const).add
    ((hd.clm_apply continuous_const).clm_apply continuous_const)

theorem jet_support (u : Test) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), tsupport u.val ⊆ core s := by
  by_cases h : (tsupport u.val).Nonempty
  · obtain ⟨z,hz',he⟩ := (compact u).exists_isMinOn h slack_smooth.continuous.continuousOn
    have hp : 0 < slack z / 2 := by
      have ha := inside u hz'
      rw [D,mem_ball_zero_iff] at ha
      unfold slack
      nlinarith [norm_nonneg z]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)] with s hs
    intro w hw
    by_contra hc
    have hle : slack z ≤ slack w := he hw
    exact (show s < slack z/2 from hs).not_ge (by linarith [outer_slack hc])
  · exact Eventually.of_forall fun _ => subset_of_eq (not_nonempty_iff_eq_empty.mp h) |>.trans (empty_subset _)

def jetSource := plane (fun x => -(Δ g) x) (jet_lap_cont hg).neg

theorem jet_green (u : Test) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ hs : 0 < s,
    2*Real.pi*⟪into u,into (jetTest hg hs)⟫_ℝ = ⟪values u,jetSource hg⟫_ℝ := by
  filter_upwards [jet_support u] with s h
  intro hs
  have h2 {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ 2 f :=
    hf.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  rw [energy,mul_inv_cancel_left₀ (by positivity : 2*Real.pi ≠ 0),
    ← DirichletEnergy.disk_mode_pairing (h2 (smooth u)) (h2 (smooth (jetTest hg hs))) (inside u),
    jetSource,← plane_values,plane_inner]
  apply setIntegral_congr_fun measurableSet_ball
  intro x _
  by_cases hx : x ∈ tsupport u.val
  · dsimp only
    rw [(laplacian_congr_nhds (jet_core hg hs (h hx))).eq_of_nhds]
  · simp [image_eq_zero_of_notMem_tsupport hx]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DirichletJetWeak -/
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
variable {g σ : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hz : ∀ z : ℂ, ‖z‖ = 1 → g z = 0)
variable {s : ℝ}

def jetAt (s : ℝ) := if hs : 0 < s then jetTest hg hs else (0 : Test)

theorem jet_adjoint (x : H0) :
    ⟪x,observe (jetSource hg)⟫_ℝ = ⟪toL2 x,jetSource hg⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

include hz in
theorem jet_weak (x : H0) :
    Tendsto (fun s => 2*Real.pi*⟪x,into (jetAt hg s)⟫_ℝ) (𝓝[>] 0)
      (𝓝 ⟪toL2 x,jetSource hg⟫_ℝ) := by
  obtain ⟨M,hM⟩ := jet_uniform hg hz
  let A := observe (jetSource hg)
  rw [← jet_adjoint]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc : Continuous (fun y => ‖x-y‖ * (2*Real.pi*M + ‖A‖)) := by fun_prop
  have he := hc.continuousAt (x := x) (gt_mem_nhds (show
    ‖x-x‖ * (2*Real.pi*M + ‖A‖) < ε by simpa using hε))
  obtain ⟨_,hu,u,rfl⟩ := mem_closure_iff_nhds.mp (dense_into x) _ he
  change ‖x-into u‖ * (2*Real.pi*M + ‖A‖) < ε at hu
  filter_upwards [jet_green hg u,self_mem_nhdsWithin] with s h hs
  have hp : 0 < s := hs
  rw [jetAt,dif_pos hp,dist_eq_norm]
  let v := into (jetTest hg hp)
  have hi : 2*Real.pi*⟪into u,v⟫_ℝ = ⟪into u,A⟫_ℝ := by
    unfold A
    rw [jet_adjoint,toL2_into]
    exact h hp
  have hid : 2*Real.pi*⟪x,v⟫_ℝ - ⟪x,A⟫_ℝ =
      2*Real.pi*⟪x-into u,v⟫_ℝ - ⟪x-into u,A⟫_ℝ := by
    rw [inner_sub_left,inner_sub_left]
    linarith
  rw [hid]
  refine (norm_sub_le _ _).trans_lt (lt_of_le_of_lt ?_ hu)
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*Real.pi),mul_add]
  refine add_le_add ?_ (norm_inner_le_norm _ _)
  refine (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (hM s hp) (norm_nonneg _))) (by positivity)).trans_eq ?_
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DirichletJetPlane -/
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
variable {g σ : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hz : ∀ z : ℂ, ‖z‖ = 1 → g z = 0)
variable {s : ℝ}

theorem jet_sub {f k : ℂ → ℝ} (hf : Continuous f) (hk : Continuous k) :
    plane f hf - plane k hk = plane (fun z => f z - k z) (hf.sub hk) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (plane f hf) (plane k hk),plane_ae _ hf,plane_ae _ hk,
    plane_ae _ (hf.sub hk)] with x hx hy hw he
  rw [hx,Pi.sub_apply,hy,hw,he]
  by_cases h : x ∈ D
  · rw [indicator_of_mem h,indicator_of_mem h,indicator_of_mem h]
  · rw [indicator_of_notMem h,indicator_of_notMem h,indicator_of_notMem h,sub_zero]

theorem jet_smul {f : ℂ → ℝ} (hf : Continuous f) (a : ℝ) :
    a • plane f hf = plane (fun z => a * f z) (continuous_const.mul hf) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul a (plane f hf),plane_ae _ hf,
    plane_ae (fun z => a * f z) (continuous_const.mul hf)] with x hx hy he
  rw [hx,Pi.smul_apply,hy,he,smul_eq_mul]
  by_cases h : x ∈ D
  · rw [indicator_of_mem h,indicator_of_mem h]
  · rw [indicator_of_notMem h,indicator_of_notMem h,mul_zero]

theorem jet_norm {f : ℂ → ℝ} (hf : Continuous f) {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ z ∈ D, ‖f z‖ ≤ M) : ‖plane f hf‖ ≤ Real.sqrt Real.pi * M := by
  have he := norm_setIntegral_le_of_norm_le_const (f := fun z => (f z)^2)
    (show volume D < ⊤ from measure_ball_lt_top) (fun z hz' => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h z hz') 2)
  apply le_of_sq_le_sq _ (by positivity)
  rw [plane_norm_sq,mul_pow,Real.sq_sqrt Real.pi_pos.le]
  rw [Real.norm_eq_abs,show volume.real D = Real.pi by simp [Measure.real,D],mul_comm (M^2)] at he
  exact (le_abs_self _).trans he

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DirichletJetLimit -/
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
variable {g σ : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hz : ∀ z : ℂ, ‖z‖ = 1 → g z = 0)
variable {s : ℝ}

include hz in
theorem jet_strong :
    Tendsto (fun s => toL2 (into (jetAt hg s))) (𝓝[>] 0) (𝓝 (plane g hg.continuous)) := by
  obtain ⟨B,hb,_,he⟩ := jet_decay hg hz
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun s : ℝ => Real.sqrt Real.pi * (2*(B*(2*s)))) (𝓝[>] 0) (𝓝 0) :=
    by
      have h : Continuous (fun s : ℝ => Real.sqrt Real.pi * (2*(B*(2*s)))) := by fun_prop
      simpa using (h.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hp : 0 < s := hs
  rw [toL2_into,← plane_values,jetAt,dif_pos hp,jet_sub]
  apply jet_norm _ (by positivity)
  intro z h
  by_cases hc : z ∈ core s
  · rw [(jet_core hg hp hc).eq_of_nhds,sub_self,norm_zero]
    positivity
  change ‖(rimTest hp).val z * g z - g z‖ ≤ _
  have hu : ‖(rimTest hp).val z‖ ≤ 1 := rim_bound hp z
  have hv := (he z h).trans (mul_le_mul_of_nonneg_left (outer_slack hc) hb)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,two_mul (B * _)]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hu).trans hv) hv

variable (hσ : ContinuousOn σ (closedBall 0 1))

include hz in
theorem jet_mode (i : ℕ) :
    ⟪toL2 (unitMode hσ i),jetSource hg⟫_ℝ =
      minMax σ i * ⟪areaMode hσ i,multiplier hσ (plane g hg.continuous)⟫_ℝ := by
  refine tendsto_nhds_unique (jet_weak hg hz (unitMode hσ i)) ?_
  have ht := (multiplier hσ).continuous.continuousAt.tendsto.comp (jet_strong hg hz)
  exact (((tendsto_const_nhds (x := areaMode hσ i)).inner ht).const_mul (minMax σ i)).congr'
    (Eventually.of_forall fun s => (unit_pair hσ i (into (jetAt hg s))).symm)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DirichletJetOperator -/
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
variable {g σ : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hz : ∀ z : ℂ, ‖z‖ = 1 → g z = 0)
variable {s : ℝ}

variable (hc : Continuous σ)

theorem jet_multiplier {f : ℂ → ℝ} (hf : Continuous f) :
    multiplier hc.continuousOn (plane f hf) =
      plane (fun z => Real.exp (σ z) * f z) (hc.rexp.mul hf) := by
  change multiply hc.continuousOn _ = _
  apply Lp.ext
  filter_upwards [multiply_ae hc.continuousOn (plane f hf),plane_ae _ hf,
    plane_ae _ (hc.rexp.mul hf)] with z h h₁ h₂
  rw [h,h₁,h₂]
  by_cases ha : z ∈ D
  · rw [indicator_of_mem ha,indicator_of_mem ha,densityRoot,if_pos (ball_subset_closedBall ha)]
  · rw [indicator_of_notMem ha,indicator_of_notMem ha,mul_zero]

theorem jet_inverse (v : Plain) {f : ℂ → ℝ} (hf : Continuous f) :
    ⟪multiplier hc.continuousOn v,
      plane (fun z => Real.exp (-σ z) * f z) (hc.neg.rexp.mul hf)⟫_ℝ =
      ⟪v,plane f hf⟫_ℝ := by
  rw [inner_plane_integral,inner_plane_integral]
  apply setIntegral_congr_ae measurableSet_ball
  filter_upwards [multiply_ae hc.continuousOn v] with z h hz'
  rw [show multiplier hc.continuousOn v z = _ from h,densityRoot,
    if_pos (ball_subset_closedBall hz'),Real.exp_neg]
  field_simp

include hz in
theorem jet_operator (i : ℕ) :
    ⟪areaMode hc.continuousOn i,plane (fun x => Real.exp (-σ x) * (-(Δ g) x))
      (hc.neg.rexp.mul (jet_lap_cont hg).neg)⟫_ℝ =
      minMax σ i * ⟪areaMode hc.continuousOn i,
        plane (fun x => Real.exp (σ x) * g x) (hc.rexp.mul hg.continuous)⟫_ℝ := by
  rw [← jet_multiplier hc hg.continuous,← jet_mode hg hz hc.continuousOn i]
  exact jet_inverse hc (toL2 (unitMode hc.continuousOn i)) (jet_lap_cont hg).neg

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DirichletJetRow -/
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
variable {σ : ℂ → ℝ} (hc : Continuous σ)
variable {F V R : ℂ → ℂ → ℝ}
variable (hF : Continuous (Function.uncurry F))
variable (hV : Continuous (Function.uncurry V))
variable (hR : Continuous (Function.uncurry R))

def unweight (σ f : ℂ → ℝ) (z : ℂ) := Real.exp (-σ z) * f z

def spatialPart (σ f : ℂ → ℝ) (z : ℂ) := Real.exp (-σ z) * (-(Δ (unweight σ f)) z)

theorem jet_conjugate {f : ℂ → ℝ} (hf : Continuous f)
    (hs : ContDiff ℝ ∞ (unweight σ f)) (hz : ∀ z : ℂ, ‖z‖ = 1 → f z = 0) (i : ℕ) :
    ⟪areaMode hc.continuousOn i,plane (spatialPart σ f)
      (hc.neg.rexp.mul (jet_lap_cont hs).neg)⟫_ℝ =
      minMax σ i * ⟪areaMode hc.continuousOn i,plane f hf⟫_ℝ := by
  have he : (fun z => Real.exp (σ z) * unweight σ f z) = f := by
    funext z
    rw [unweight,← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
  have hh := jet_operator hs (fun z h => by simp [unweight,hz z h]) hc i
  exact hh.trans (congrArg (fun a : Plain => minMax σ i * ⟪areaMode hc.continuousOn i,a⟫_ℝ)
    (by congr 1))

theorem jet_row (hs : ∀ y, ContDiff ℝ ∞ (unweight σ (F y)))
    (hz : ∀ y z : ℂ, ‖z‖ = 1 → F y z = 0)
    (he : ∀ y z, R y z - V y z = spatialPart σ (F y) z) (i : ℕ) :
    kernelRow hc.continuousOn hV i = kernelRow hc.continuousOn hR i -
      minMax σ i • kernelRow hc.continuousOn hF i := by
  have ha (y : ℂ) : columnCoord hc.continuousOn hR i y -
      columnCoord hc.continuousOn hV i y =
      minMax σ i * columnCoord hc.continuousOn hF i y := by
    unfold columnCoord kernelColumn
    rw [← inner_sub_right,jet_sub]
    refine Eq.trans ?_ (jet_conjugate hc (column_cont hF y) (hs y) (hz y) i)
    have hb := funext (he y)
    congr 2
  rw [eq_sub_iff_add_eq,add_comm,← eq_sub_iff_add_eq]
  symm
  rw [kernelRow,kernelRow,kernelRow,jet_sub,jet_smul]
  have hb := funext ha
  congr 1

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## TimeJetSlab -/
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
variable {σ : ℂ → ℝ} (hc : Continuous σ)
variable {T t s : ℝ} {G V R : ℝ → ℂ → ℂ → ℝ}
variable (hG : ∀ s, Continuous (Function.uncurry (G s)))
variable (hV : ∀ s, Continuous (Function.uncurry (V s)))
variable (hR : ∀ s, Continuous (Function.uncurry (R s)))

def spaceTime (V : ℝ → ℂ → ℂ → ℝ) (p : ℝ × ℂ × ℂ) := V p.1 p.2.1 p.2.2

def sectionTime (T : ℝ) := Ioo 0 T ×ˢ
  (closedBall (0:ℂ) 1 ×ˢ closedBall (0:ℂ) 1)

variable (hv : ContinuousOn (spaceTime V) (sectionTime T))
variable (hd : ∀ s ∈ Ioo 0 T, ∀ y x, HasDerivAt (fun u => G u y x) (V s y x) s)

include hv in
theorem slab_uniform (ht : t ∈ Ioo 0 T) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ball t d ⊆ Ioo 0 T ∧
      ∀ s ∈ ball t d, ∀ y ∈ D, ∀ x ∈ D, ‖V s y x - V t y x‖ ≤ ε := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_Ioo.mem_nhds ht)
  have hk := isCompact_closedBall (0:ℂ) 1
  have hf := ((isCompact_closedBall t r).prod (hk.prod hk)).uniformContinuousOn_of_continuous
    (hv.mono (prod_mono hs (Subset.refl _)))
  obtain ⟨d,hp,h⟩ := Metric.uniformContinuousOn_iff.mp hf ε he
  have hu := (ball_subset_ball (min_le_left r d) (x := t)).trans ball_subset_closedBall
  refine ⟨min r d,lt_min hr hp,hu.trans hs,fun s hst y hy x hx => ?_⟩
  have ha := And.intro (ball_subset_closedBall hy) (ball_subset_closedBall hx)
  have hb : dist (s,y,x) (t,y,x) < d := by
    rw [Prod.dist_eq,dist_self]
    exact max_lt (lt_of_lt_of_le (mem_ball.mp hst) (min_le_right _ _)) hp
  rw [← dist_eq_norm]
  exact (h (s,y,x) ⟨hu hst,ha⟩ (t,y,x) ⟨mem_closedBall_self hr.le,ha⟩ hb).le

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## TimeJetLinear -/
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
variable {σ : ℂ → ℝ} (hc : Continuous σ)
variable {T t s : ℝ} {G V R : ℝ → ℂ → ℂ → ℝ}
variable (hG : ∀ s, Continuous (Function.uncurry (G s)))
variable (hV : ∀ s, Continuous (Function.uncurry (V s)))
variable (hR : ∀ s, Continuous (Function.uncurry (R s)))

variable (hv : ContinuousOn (spaceTime V) (sectionTime T))
variable (hd : ∀ s ∈ Ioo 0 T, ∀ y x, HasDerivAt (fun u => G u y x) (V s y x) s)

include hd hv in
theorem slab_linear (ht : t ∈ Ioo 0 T) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s in 𝓝 t, ∀ y ∈ D, ∀ x ∈ D,
      ‖G s y x - G t y x - (s-t)*V t y x‖ ≤ ε * ‖s-t‖ := by
  obtain ⟨d,hp,hu,h⟩ := slab_uniform hv ht he
  filter_upwards [ball_mem_nhds t hp] with s hs
  intro y hy x hx
  let f := fun r : ℝ => G r y x - r*V t y x
  have hf (r : ℝ) (hr : r ∈ ball t d) : HasDerivAt f (V r y x - V t y x) r := by
    simpa only [one_mul] using (hd r (hu hr) y x).sub ((hasDerivAt_id' r).mul_const (V t y x))
  have ha := (convex_ball t d).norm_image_sub_le_of_norm_deriv_le
    (fun r hr => (hf r hr).differentiableAt)
    (fun r hr => by rw [(hf r hr).deriv]; exact h r hr y hy x hx) (mem_ball_self hp) hs
  rw [show G s y x - G t y x - (s-t)*V t y x = f s - f t by unfold f; ring]
  exact ha

theorem column_linear (i : ℕ) {y : ℂ} {M : ℝ} (hm : 0 ≤ M)
    (he : ∀ x ∈ D, ‖G s y x - G t y x - (s-t)*V t y x‖ ≤ M) :
    ‖columnCoord hc.continuousOn (hG s) i y - columnCoord hc.continuousOn (hG t) i y -
      (s-t) * columnCoord hc.continuousOn (hV t) i y‖ ≤ Real.sqrt Real.pi * M := by
  unfold columnCoord kernelColumn
  rw [← inner_sub_right,← real_inner_smul_right,← inner_sub_right,jet_smul,jet_sub,jet_sub]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [(area_orthonormal hc.continuousOn).norm_eq_one i,one_mul]
  exact jet_norm _ hm he

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## TimeJetDerivative -/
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
variable {σ : ℂ → ℝ} (hc : Continuous σ)
variable {T t s : ℝ} {G V R : ℝ → ℂ → ℂ → ℝ}
variable (hG : ∀ s, Continuous (Function.uncurry (G s)))
variable (hV : ∀ s, Continuous (Function.uncurry (V s)))
variable (hR : ∀ s, Continuous (Function.uncurry (R s)))

variable (hv : ContinuousOn (spaceTime V) (sectionTime T))
variable (hd : ∀ s ∈ Ioo 0 T, ∀ y x, HasDerivAt (fun u => G u y x) (V s y x) s)

include hd hv in
theorem row_linear (ht : t ∈ Ioo 0 T) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s in 𝓝 t, ∀ i, ‖kernelRow hc.continuousOn (hG s) i -
      kernelRow hc.continuousOn (hG t) i -
      (s-t) • kernelRow hc.continuousOn (hV t) i‖ ≤ ε * ‖s-t‖ := by
  filter_upwards [slab_linear hv hd ht (div_pos he Real.pi_pos)] with s hs
  intro i
  unfold kernelRow
  rw [jet_smul,jet_sub,jet_sub]
  refine (jet_norm _ (M := Real.sqrt Real.pi * (ε/Real.pi * ‖s-t‖)) (by positivity) (fun y hy =>
    column_linear hc hG hV i (M := ε/Real.pi * ‖s-t‖) (by positivity) (hs y hy))).trans_eq ?_
  rw [← mul_assoc,← sq,Real.sq_sqrt Real.pi_pos.le,← mul_assoc,
    mul_div_cancel₀ _ Real.pi_pos.ne']

include hd hv in
theorem row_derivative (ht : t ∈ Ioo 0 T) (i : ℕ) :
    HasDerivAt (fun s => kernelRow hc.continuousOn (hG s) i)
      (kernelRow hc.continuousOn (hV t) i) t := by
  rw [hasDerivAt_iff_tendsto]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [row_linear hc hG hV hv hd ht (half_pos hε)] with s hs
  rw [dist_zero_right,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (hs i) (by positivity)).trans_lt ?_
  by_cases h : s = t
  · simp [h,hε]
  rw [mul_left_comm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)),mul_one]
  exact half_lt_self hε

include hd hv hV in
theorem dirichlet_derivative (ht : t ∈ Ioo 0 T)
    (hs : ∀ y, ContDiff ℝ ∞ (unweight σ (G t y)))
    (hz : ∀ y z : ℂ, ‖z‖ = 1 → G t y z = 0)
    (he : ∀ y z, R t y z - V t y z = spatialPart σ (G t y) z) (i : ℕ) :
    HasDerivAt (fun s => kernelRow hc.continuousOn (hG s) i)
      (kernelRow hc.continuousOn (hR t) i -
        minMax σ i • kernelRow hc.continuousOn (hG t) i) t := by
  rw [← jet_row hc (hG t) (hV t) (hR t) hs hz he i]
  exact row_derivative hc hG hV hv hd ht i

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## TimeJetSpatial -/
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
variable {σ : ℂ → ℝ} (hc : Continuous σ)
variable {T t s : ℝ} {G V R : ℝ → ℂ → ℂ → ℝ}
variable (hG : ∀ s, Continuous (Function.uncurry (G s)))
variable (hV : ∀ s, Continuous (Function.uncurry (V s)))
variable (hR : ∀ s, Continuous (Function.uncurry (R s)))

variable {F : ℂ → ℂ → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry F))
variable (hσ : ContDiff ℝ ∞ σ)

include hf in
theorem slice_smooth (y : ℂ) : ContDiff ℝ ∞ (F y) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

include hf in
theorem slice_direction (v : ℂ) :
    ContDiff ℝ ∞ (Function.uncurry (fun y => direction (F y) v)) := by
  have he : Function.uncurry (fun y => direction (F y) v) =
      fun p => fderiv ℝ (Function.uncurry F) p (0,v) := by
    funext ⟨y,x⟩
    have hi := (hasFDerivAt_const y x (𝕜 := ℝ)).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
    have hh := ((hf.differentiable (by simp) (y,x)).hasFDerivAt.comp x hi).fderiv
    change fderiv ℝ (Function.uncurry F ∘ (fun u => (y,u))) x v = _
    rw [hh]
    simp
  rw [he]
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem lap_direction {f : ℂ → ℝ} (hg : ContDiff ℝ ∞ f) (z : ℂ) :
    (Δ f) z = direction (direction f 1) 1 z +
      direction (direction f Complex.I) Complex.I z := by
  have hd := (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have he (v : ℂ) : direction (direction f v) v z = fderiv ℝ (fderiv ℝ f) z v v := by
    unfold direction
    rw [fderiv_clm_apply (hd z) (differentiableAt_const (c := v))]
    simp
  simp [he,laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_two_apply]

include hf in
theorem slice_lap : ContDiff ℝ ∞ (fun p : ℂ × ℂ => (Δ (F p.1)) p.2) := by
  simp_rw [lap_direction (slice_smooth hf _)]
  exact (slice_direction (slice_direction hf 1) 1).add
    (slice_direction (slice_direction hf Complex.I) Complex.I)

include hf hσ in
theorem slice_unweight : ContDiff ℝ ∞ (Function.uncurry (fun y => unweight σ (F y))) :=
  ((hσ.comp contDiff_snd).neg.exp).mul hf

include hf hσ in
theorem slice_spatial : ContDiff ℝ ∞ (Function.uncurry (fun y => spatialPart σ (F y))) :=
  ((hσ.comp contDiff_snd).neg.exp).mul (slice_lap (slice_unweight hf hσ)).neg

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## TimeJetSlope -/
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
variable {σ : ℂ → ℝ} (hc : Continuous σ)
variable {T t s : ℝ} {G V R : ℝ → ℂ → ℂ → ℝ}
variable (hG : ∀ s, Continuous (Function.uncurry (G s)))
variable (hV : ∀ s, Continuous (Function.uncurry (V s)))
variable (hR : ∀ s, Continuous (Function.uncurry (R s)))

variable {F : ℂ → ℂ → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry F))
variable (hσ : ContDiff ℝ ∞ σ)

variable (ha : ∀ t, ContDiff ℝ ∞ (Function.uncurry (G t)))
variable (hb : ∀ t ∈ Ioo 0 T, ∀ y x, ContDiffAt ℝ 1 (spaceTime G) (t,y,x))

def kernelSpeed (T : ℝ) (G : ℝ → ℂ → ℂ → ℝ) (t : ℝ) (y x : ℂ) :=
  if t ∈ Ioo 0 T then deriv (fun s => G s y x) t else 0

def kernelResidual (T : ℝ) (σ : ℂ → ℝ) (G : ℝ → ℂ → ℂ → ℝ) (t : ℝ) (y x : ℂ) :=
  kernelSpeed T G t y x + spatialPart σ (G t y) x

include hb in
theorem speed_chain (ht : t ∈ Ioo 0 T) (y x : ℂ) :
    HasDerivAt (fun s => G s y x) (fderiv ℝ (spaceTime G) (t,y,x) (1,0)) t := by
  have hi := (hasDerivAt_id' t).prodMk (hasDerivAt_const t (y,x))
  exact ((hb t ht y x).differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt t hi

include hb in
theorem speed_derivative (ht : t ∈ Ioo 0 T) (y x : ℂ) :
    HasDerivAt (fun s => G s y x) (kernelSpeed T G t y x) t := by
  rw [kernelSpeed,if_pos ht,(speed_chain hb ht y x).deriv]
  exact speed_chain hb ht y x

include hb in
theorem speed_at (ht : t ∈ Ioo 0 T) (y x : ℂ) :
    ContinuousAt (spaceTime (kernelSpeed T G)) (t,y,x) := by
  have h := ((hb t ht y x).fderiv_right (m := 0) (by simp)).continuousAt
  refine (h.clm_apply (continuousAt_const (y := ((1:ℝ),(0:ℂ × ℂ))))).congr ?_
  filter_upwards [continuousAt_fst.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht)] with p hp
  have hp' : p.1 ∈ Ioo 0 T := hp
  rw [spaceTime,kernelSpeed,if_pos hp',(speed_chain hb hp' p.2.1 p.2.2).deriv]

include hb in
theorem speed_slab : ContinuousOn (spaceTime (kernelSpeed T G)) (sectionTime T) :=
  fun p h => (speed_at hb h.1 p.2.1 p.2.2).continuousWithinAt

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## TimeJetEquation -/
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
variable {σ : ℂ → ℝ} (hc : Continuous σ)
variable {T t s : ℝ} {G V R : ℝ → ℂ → ℂ → ℝ}
variable (hG : ∀ s, Continuous (Function.uncurry (G s)))
variable (hV : ∀ s, Continuous (Function.uncurry (V s)))
variable (hR : ∀ s, Continuous (Function.uncurry (R s)))

variable {F : ℂ → ℂ → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry F))
variable (hσ : ContDiff ℝ ∞ σ)

variable (ha : ∀ t, ContDiff ℝ ∞ (Function.uncurry (G t)))
variable (hb : ∀ t ∈ Ioo 0 T, ∀ y x, ContDiffAt ℝ 1 (spaceTime G) (t,y,x))

variable (hz : ∀ t ∈ Ioo 0 T, ∀ y z : ℂ, ‖z‖ = 1 → G t y z = 0)

include hb in
theorem speed_cont (s : ℝ) :
    Continuous (Function.uncurry (kernelSpeed T G s)) := by
  by_cases h : s ∈ Ioo 0 T
  · rw [continuous_iff_continuousAt]
    intro z
    exact (speed_at hb h z.1 z.2).comp (f := fun p : ℂ × ℂ => (s,p))
      (continuousAt_const.prodMk continuousAt_id)
  · rw [show Function.uncurry (kernelSpeed T G s) = fun _ => 0 by
      funext p
      exact if_neg h]
    exact continuous_const

include hb ha hσ in
theorem residual_cont (s : ℝ) :
    Continuous (Function.uncurry (kernelResidual T σ G s)) :=
  (speed_cont hb s).add (slice_spatial (ha s) hσ).continuous

include hz in
theorem row_equation (ht : t ∈ Ioo 0 T) (i : ℕ) :
    HasDerivAt (fun s => kernelRow hσ.continuous.continuousOn (ha s).continuous i)
      (kernelRow hσ.continuous.continuousOn (residual_cont hσ ha hb t) i -
        minMax σ i • kernelRow hσ.continuous.continuousOn (ha t).continuous i) t := by
  exact dirichlet_derivative hσ.continuous (fun s => (ha s).continuous)
    (speed_cont hb) (residual_cont hσ ha hb) (speed_slab hb)
    (fun _ h => speed_derivative hb h) ht
    (slice_smooth (slice_unweight (ha t) hσ)) (hz t ht)
    (fun y z => by rw [kernelResidual,add_sub_cancel_left]) i

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## TimeJetComparison -/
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
variable {σ : ℂ → ℝ} (hc : Continuous σ)
variable {T t s : ℝ} {G V R : ℝ → ℂ → ℂ → ℝ}
variable (hG : ∀ s, Continuous (Function.uncurry (G s)))
variable (hV : ∀ s, Continuous (Function.uncurry (V s)))
variable (hR : ∀ s, Continuous (Function.uncurry (R s)))

variable {F : ℂ → ℂ → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry F))
variable (hσ : ContDiff ℝ ∞ σ)

variable (ha : ∀ t, ContDiff ℝ ∞ (Function.uncurry (G t)))
variable (hb : ∀ t ∈ Ioo 0 T, ∀ y x, ContDiffAt ℝ 1 (spaceTime G) (t,y,x))

variable (hz : ∀ t ∈ Ioo 0 T, ∀ y z : ℂ, ‖z‖ = 1 → G t y z = 0)

open Asymptotics
variable {q : ℂ → ℝ} (hq : ContinuousOn q (closedBall 0 1))
variable {K : ℝ}

def residualSize (T : ℝ) (σ : ℂ → ℝ) (G : ℝ → ℂ → ℂ → ℝ) (s : ℝ) :=
  ∫ y in D, ∫ x in D, (kernelResidual T σ G s y x)^2

include hb hz in
theorem classical_comparison (ht : 0 < T)
    (hi : ∀ i, Tendsto (fun s => kernelRow hσ.continuous.continuousOn (ha s).continuous i)
      (𝓝[>] 0) (𝓝 (probeMode hσ.continuous.continuousOn hq i)))
    (hr : ∀ s ∈ Ioo 0 T, residualSize T σ G s ≤ K) :
    (fun t => kernelDiagonal G t - localHeat hσ.continuous.continuousOn q t)
      =O[𝓝[>] 0] (fun t : ℝ => t^(1/2:ℝ)) :=
  kernel_comparison hσ.continuous.continuousOn hq (fun s => (ha s).continuous)
    (residual_cont hσ ha hb) ht hi (fun _ h => row_equation hσ ha hb hz h) hr

include hb hz in
theorem classical_expansion {a b c : ℝ} (ht : 0 < T)
    (hi : ∀ i, Tendsto (fun s => kernelRow hσ.continuous.continuousOn (ha s).continuous i)
      (𝓝[>] 0) (𝓝 (probeMode hσ.continuous.continuousOn hq i)))
    (hr : ∀ s ∈ Ioo 0 T, residualSize T σ G s ≤ K)
    (h : hasExpansion (kernelDiagonal G) a b c (1/2)) :
    hasExpansion (localHeat hσ.continuous.continuousOn q) a b c (1/2) :=
  kernel_expansion hσ.continuous.continuousOn hq (fun s => (ha s).continuous)
    (residual_cont hσ ha hb) ht hi (fun _ h' => row_equation hσ ha hb hz h') hr h

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## InitialRowLimit -/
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

theorem row_endpoint {a : ℝ → Plain} (ht : 0 < T)
    (hu : UniformContinuousOn a (Ioo 0 T)) :
    ∃ u, Tendsto a (𝓝[>] 0) (𝓝 u) := by
  rw [← cauchy_map_iff_exists_tendsto,cauchy_map_iff']
  have hi : Ioo 0 T ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT ht
  have hc : Cauchy (𝓝[>] (0:ℝ)) := (show Cauchy (𝓝 (0:ℝ)) from cauchy_nhds).mono nhdsWithin_le_nhds
  exact Tendsto.mono_left hu (le_inf hc.2 (le_principal_iff.mpr (prod_mem_prod hi hi)))

theorem row_factor {a : ℝ → Plain} {r : Plain} {b : ℝ}
    (h : HasDerivAt a (r - b • a s) s) :
    HasDerivAt (fun t => Real.exp (b*t) • a t) (Real.exp (b*s) • r) s := by
  have he := (((hasDerivAt_id' s).const_mul b).exp).smul h
  simp only [mul_one,smul_sub,mul_smul] at he
  convert he using 1
  abel

theorem row_existence {a r : ℝ → Plain} {b : ℝ} (hb : 0 ≤ b) (ht : 0 < T)
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt a (r s - b • a s) s)
    (hk : ∀ s ∈ Ioo 0 T, ‖r s‖^2 ≤ K) :
    ∃ u, Tendsto a (𝓝[>] 0) (𝓝 u) := by
  let M : NNReal := ⟨Real.exp (b*T) * Real.sqrt K,by positivity⟩
  have he (s : ℝ) (hs : s ∈ Ioo 0 T) := row_factor (hd s hs)
  have hl : LipschitzOnWith M (fun t => Real.exp (b*t) • a t) (Ioo 0 T) := by
    apply (convex_Ioo (0:ℝ) T).lipschitzOnWith_of_nnnorm_deriv_le
      (fun s hs => (he s hs).differentiableAt)
    intro s hs
    rw [(he s hs).deriv]
    change ‖Real.exp (b*s) • r s‖ ≤ Real.exp (b*T) * Real.sqrt K
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le hb))
      (Real.le_sqrt_of_sq_le (hk s hs)) (norm_nonneg _) (Real.exp_pos _).le
  obtain ⟨v,hv⟩ := row_endpoint ht hl.uniformContinuousOn
  have hc : Continuous (fun s => Real.exp (b*s)) := by fun_prop
  have h₁ := ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).inv₀
    (Real.exp_pos _).ne'
  refine ⟨v,?_⟩
  simpa only [mul_zero,Real.exp_zero,inv_one,one_smul,inv_smul_smul₀ (Real.exp_pos _).ne']
    using h₁.smul hv

end DiskDet.Sobolev.DirichletHeat

end
end
