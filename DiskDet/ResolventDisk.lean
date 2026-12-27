import DiskDet.ResolventDensity
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! ## ResolventMultiply -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))

def multiply : Plain →ₗ[ℝ] Plain where
  toFun u := (product_mem hσ u).toLp _
  map_add' u v := by
    refine (MemLp.toLp_congr (product_mem hσ (u+v))
      ((product_mem hσ u).add (product_mem hσ v)) ?_).trans (MemLp.toLp_add _ _)
    filter_upwards [Lp.coeFn_add u v] with z hz
    rw [hz,Pi.add_apply,Pi.add_apply,mul_add]
  map_smul' c u := by
    refine (MemLp.toLp_congr (product_mem hσ (c • u))
      ((product_mem hσ u).const_smul c) ?_).trans (MemLp.toLp_const_smul _ _)
    filter_upwards [Lp.coeFn_smul c u] with z hz
    simp only [hz,Pi.smul_apply,smul_eq_mul,mul_left_comm]

theorem multiply_ae (u : Plain) :
    ⇑(multiply hσ u) =ᵐ[volume] fun z => densityRoot σ z * u z :=
  (product_mem hσ u).coeFn_toLp

def multiplier : Plain →L[ℝ] Plain :=
  (multiply hσ).mkContinuous (root_bound hσ).choose fun u => by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [multiply_ae hσ u] with z hz
    rw [hz,norm_mul]
    exact mul_le_mul_of_nonneg_right ((root_bound hσ).choose_spec z) (norm_nonneg _)

theorem multiplier_inj : Function.Injective (multiplier hσ) := by
  intro u v he
  change multiply hσ u = multiply hσ v at he
  have hu := multiply_ae hσ u
  rw [he] at hu
  apply Lp.ext
  filter_upwards [hu,multiply_ae hσ v] with z hz hv
  exact mul_left_cancel₀ (root_pos σ z).ne' (hz.symm.trans hv)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ResolventForm -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))

def weighted := (multiplier hσ).comp toL2

theorem weighted_inj : Function.Injective (weighted hσ) :=
  (multiplier_inj hσ).comp toL2_injective

theorem weighted_form (u v : Test) :
    ⟪weighted hσ (into u),weighted hσ (into v)⟫_ℝ =
      ∫ z in D, Real.exp (2 * σ z) * u.val z * v.val z := by
  rw [weighted,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    toL2_into,toL2_into,L2.inner_def,← integral_indicator measurableSet_ball]
  change (∫ z, ⟪multiply hσ (values u) z,multiply hσ (values v) z⟫_ℝ) = _
  apply integral_congr_ae
  filter_upwards [multiply_ae hσ (values u),multiply_ae hσ (values v),
    values_ae u,values_ae v] with z hu hv h₁ h₂
  rw [RCLike.inner_apply',hu,hv,h₁,h₂]
  by_cases h : z ∈ D
  · rw [indicator_of_mem h,densityRoot,if_pos (ball_subset_closedBall h),two_mul,Real.exp_add]
    simp
    ring
  · have hz : u.val z = 0 := image_eq_zero_of_notMem_tsupport (fun hh => h (inside u hh))
    rw [indicator_of_notMem h,hz]
    simp

theorem weighted_mass (u : Test) : ‖weighted hσ (into u)‖^2 = mass σ u := by
  rw [← real_inner_self_eq_norm_sq,weighted_form,mass]
  simp only [sq,mul_assoc]

theorem weighted_compact : IsCompactOperator (weighted hσ) :=
  compact_embedding.clm_comp (multiplier hσ)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ResolventGreen -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))

/-- Inverse in the energy space. The factor converts normalized energy
into the unnormalized Dirichlet form of the Laplacian. -/
def green : H0 →L[ℝ] H0 := (2 * Real.pi)⁻¹ •
    ((weighted hσ).adjoint.comp (weighted hσ))

theorem green_compact : IsCompactOperator (green hσ) :=
  (weighted_compact hσ).clm_comp ((2 * Real.pi)⁻¹ • (weighted hσ).adjoint)

theorem green_pair (u v : H0) :
    ⟪green hσ u,v⟫_ℝ = (2 * Real.pi)⁻¹ * ⟪weighted hσ u,weighted hσ v⟫_ℝ := by
  rw [green,ContinuousLinearMap.smul_apply,real_inner_smul_left,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_left]

theorem green_symm : (green hσ).toLinearMap.IsSymmetric := by
  intro u v
  change ⟪green hσ u,v⟫_ℝ = ⟪u,green hσ v⟫_ℝ
  rw [real_inner_comm (green hσ v) u,green_pair,green_pair,real_inner_comm]

theorem green_pos {u : H0} (hu : u ≠ 0) : 0 < ⟪green hσ u,u⟫_ℝ := by
  have hn : weighted hσ u ≠ 0 := fun h => hu (weighted_inj hσ
    (h.trans (map_zero _).symm))
  rw [green_pair,real_inner_self_eq_norm_sq]
  exact mul_pos (by positivity) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn))

theorem green_inj : Function.Injective (green hσ) := by
  intro u v he
  by_contra h
  have hp := green_pos hσ (sub_ne_zero.mpr h)
  rw [map_sub,he,sub_self,inner_zero_left] at hp
  exact lt_irrefl _ hp

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ResolventWeak -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))

/-- Weak Dirichlet equation in the energy closure of disk tests. -/
def weakMode (r : ℝ) (u : H0) : Prop :=
  u ≠ 0 ∧ ∀ f : Test, 2 * Real.pi * ⟪u,into f⟫_ℝ =
    r * ⟪weighted hσ u,weighted hσ (into f)⟫_ℝ

theorem weak_iff (r : ℝ) (u : H0) :
    weakMode hσ r u ↔ u ≠ 0 ∧ u = r • green hσ u := by
  have hp : 2 * Real.pi ≠ 0 := by positivity
  have hw (f : Test) : ⟪r • green hσ u,into f⟫_ℝ =
      (2 * Real.pi)⁻¹ * (r * ⟪weighted hσ u,weighted hσ (into f)⟫_ℝ) := by
    rw [real_inner_smul_left,green_pair,mul_left_comm]
  refine and_congr_right fun _ => ⟨fun h => ?_,fun h f => ?_⟩
  · have he : (fun v => ⟪u,v⟫_ℝ) = (fun v => ⟪r • green hσ u,v⟫_ℝ) := by
      apply dense_into.equalizer (by fun_prop) (by fun_prop)
      funext f
      simp only [Function.comp_apply,hw,← h f,inv_mul_cancel_left₀ hp]
    exact ext_inner_right ℝ fun y => congrFun he y
  · have he := hw f
    rw [← h] at he
    rw [he,mul_inv_cancel_left₀ hp]

theorem weak_positive {r : ℝ} {u : H0} (hu : weakMode hσ r u) : 0 < r := by
  obtain ⟨hn,he⟩ := (weak_iff hσ r u).mp hu
  have h : 0 < ⟪u,u⟫_ℝ := by rw [real_inner_self_eq_norm_sq]; positivity
  nth_rw 1 [he] at h
  rw [real_inner_smul_left] at h
  exact pos_of_mul_pos_left h (green_pos hσ hn).le

theorem weak_eigen {r : ℝ} (hp : 0 < r) (u : H0) :
    weakMode hσ r u ↔ Module.End.HasEigenvector (green hσ).toLinearMap r⁻¹ u := by
  rw [weak_iff,Module.End.hasEigenvector_iff,Module.End.mem_eigenspace_iff]
  change _ ↔ green hσ u = r⁻¹ • u ∧ u ≠ 0
  constructor
  · rintro ⟨hn,he⟩
    refine ⟨?_,hn⟩
    exact (inv_smul_smul₀ hp.ne' _).symm.trans (congrArg (r⁻¹ • ·) he.symm)
  · rintro ⟨he,hn⟩
    exact ⟨hn,by rw [he,smul_inv_smul₀ hp.ne']⟩

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ResolventPeak -/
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
  (V : Submodule ℝ H0)

def readings := {r : ℝ | ∃ x ∈ V, ‖x‖ = 1 ∧ ⟪green hσ x,x⟫_ℝ = r}
def peak := sSup (readings hσ V)

theorem unit_in {x : H0} (hx : x ∈ V) (hn : x ≠ 0) :
    ‖x‖⁻¹ • x ∈ V ∧ ‖‖x‖⁻¹ • x‖ = 1 := by
  refine ⟨V.smul_mem _ hx,?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀
    (norm_ne_zero_iff.mpr hn)]

theorem readings_bdd : BddAbove (readings hσ V) := by
  refine ⟨‖green hσ‖,?_⟩
  rintro _ ⟨u,_,hu,rfl⟩
  have ht := (green hσ).le_opNorm u
  rw [hu,mul_one] at ht
  refine (real_inner_le_norm _ _).trans ?_
  rw [hu,mul_one]
  exact ht

theorem peak_le {x : H0} (hx : x ∈ V) (hn : ‖x‖ = 1) :
    ⟪green hσ x,x⟫_ℝ ≤ peak hσ V :=
  le_csSup (readings_bdd hσ V) ⟨x,hx,hn,rfl⟩

theorem peak_pos {x : H0} (hx : x ∈ V) (hn : x ≠ 0) :
    0 < peak hσ V := by
  obtain ⟨hu,he⟩ := unit_in V hx hn
  exact (green_pos hσ (norm_ne_zero_iff.mp (he.trans_ne one_ne_zero))).trans_le
    (peak_le hσ V hu he)

theorem peak_bound {x : H0} (hx : x ∈ V) :
    ⟪green hσ x,x⟫_ℝ ≤ peak hσ V * ‖x‖^2 := by
  by_cases hn : x = 0
  · simp [hn]
  obtain ⟨hu,he⟩ := unit_in V hx hn
  have h := peak_le hσ V hu he
  rw [map_smul,real_inner_smul_left,real_inner_smul_right,← mul_assoc,
    ← mul_inv,← sq,inv_mul_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)),mul_comm] at h
  exact h

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ResolventDefect -/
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
  (V : Submodule ℝ H0)

def Stable := ∀ x ∈ V, green hσ x ∈ V

theorem unit_cross {x y : H0} (hx : x ∈ V) (hu : ‖x‖ = 1)
    (hy : y ∈ V) (hv : ‖y‖ = 1) : ⟪green hσ x,y⟫_ℝ ≤ peak hσ V := by
  have h : 0 ≤ ⟪green hσ (x-y),x-y⟫_ℝ := by
    by_cases he : x-y = 0
    · simp [he]
    exact (green_pos hσ he).le
  have he : ⟪green hσ y,x⟫_ℝ = ⟪green hσ x,y⟫_ℝ :=
    (green_symm hσ y x).trans (real_inner_comm _ _)
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,he] at h
  linarith [peak_le hσ V hx hu,peak_le hσ V hy hv]

theorem green_bound (hv : Stable hσ V) {x : H0} (hx : x ∈ V) (hu : ‖x‖ = 1) :
    ‖green hσ x‖ ≤ peak hσ V := by
  have hn : green hσ x ≠ 0 := fun he => (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))
    (green_inj hσ (he.trans (map_zero _).symm))
  obtain ⟨hy,he⟩ := unit_in V (hv x hx) hn
  have hb := unit_cross hσ V hx hu hy he
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,sq,
    inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hn)] at hb
  exact hb

theorem defect (hv : Stable hσ V) {x : H0} (hx : x ∈ V) (hu : ‖x‖ = 1) :
    ‖green hσ x - peak hσ V • x‖^2 ≤
      2 * peak hσ V * (peak hσ V - ⟪green hσ x,x⟫_ℝ) := by
  have hs := pow_le_pow_left₀ (norm_nonneg _) (green_bound hσ V hv hx hu) 2
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,hu,mul_one,Real.norm_eq_abs,sq_abs]
  linarith

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ResolventMax -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open InnerProductSpace
variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1)) (V : Submodule ℝ H0)

theorem maximizing {x : H0} (hx : x ∈ V) (hn : x ≠ 0) :
    ∃ u : ℕ → H0, (∀ i, u i ∈ V) ∧ (∀ i, ‖u i‖ = 1) ∧
      Tendsto (fun i => ⟪green hσ (u i),u i⟫_ℝ) atTop (𝓝 (peak hσ V)) := by
  obtain ⟨hu,he⟩ := unit_in V hx hn
  have hh : (readings hσ V).Nonempty := ⟨_,_,hu,he,rfl⟩
  obtain ⟨v,_,_,ht,hv⟩ := (isLUB_csSup hh (readings_bdd hσ V)).exists_seq_monotone_tendsto hh
  change ∀ i, ∃ u ∈ V, ‖u‖ = 1 ∧ ⟪green hσ u,u⟫_ℝ = v i at hv
  choose u h₁ h₂ h₃ using hv
  exact ⟨u,h₁,h₂,ht.congr' (Eventually.of_forall fun i => (h₃ i).symm)⟩

theorem almost_mode (hv : Stable hσ V) {x : H0} (hx : x ∈ V) (hn : x ≠ 0) :
    ∃ u : ℕ → H0, (∀ i, u i ∈ V) ∧ (∀ i, ‖u i‖ = 1) ∧
      Tendsto (fun i => green hσ (u i) - peak hσ V • u i) atTop (𝓝 0) := by
  obtain ⟨u,hu,he,ht⟩ := maximizing hσ V hx hn
  refine ⟨u,hu,he,?_⟩
  have h := ((ht.const_sub (peak hσ V)).const_mul (2 * peak hσ V)).sqrt
  rw [sub_self,mul_zero,Real.sqrt_zero] at h
  exact squeeze_zero_norm (fun i => Real.le_sqrt_of_sq_le (defect hσ V hv (hu i) (he i))) h

theorem attain_peak (hv : Stable hσ V) (hc : IsClosed (V : Set H0))
    {x : H0} (hx : x ∈ V) (hn : x ≠ 0) :
    ∃ y ∈ V, ‖y‖ = 1 ∧ green hσ y = peak hσ V • y := by
  obtain ⟨u,hu,he,ht⟩ := almost_mode hσ V hv hx hn
  obtain ⟨K,hK,hsub⟩ := (green_compact hσ).image_closedBall_subset_compact 1
  obtain ⟨z,_,φ,hφ,hz⟩ := hK.tendsto_subseq
    (x := fun i => green hσ (u i)) (fun i => hsub ⟨u i,mem_closedBall_zero_iff.mpr (he i).le,rfl⟩)
  have hp := peak_pos hσ V hx hn
  have h₁ := (hz.sub (ht.comp hφ.tendsto_atTop)).const_smul (peak hσ V)⁻¹
  simp only [Function.comp_apply,sub_sub_cancel,sub_zero,inv_smul_smul₀ hp.ne'] at h₁
  let y := (peak hσ V)⁻¹ • z
  have h₂ : Tendsto (fun i => u (φ i)) atTop (𝓝 y) := h₁
  refine ⟨y,hc.mem_of_tendsto h₂ (Eventually.of_forall fun _ => hu _),?_,?_⟩
  · exact tendsto_nhds_unique h₂.norm (tendsto_const_nhds.congr'
      (Eventually.of_forall fun _ => (he _).symm))
  · have hz' : green hσ y = z := tendsto_nhds_unique
      ((green hσ).continuous.continuousAt.tendsto.comp h₂) hz
    rw [hz',show y = (peak hσ V)⁻¹ • z from rfl,smul_inv_smul₀ hp.ne']

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ResolventStage -/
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

structure Stage where
  U : Submodule ℝ H0
  fin : FiniteDimensional ℝ U
  stable : Stable hσ U

namespace Stage
variable {hσ} (S : Stage hσ)

theorem outside : ∃ x ∈ S.Uᗮ, x ≠ 0 := by
  letI := S.fin
  by_contra! h
  apply infinite_dimensional
  apply FiniteDimensional.of_surjective S.U.subtype
  intro x
  exact ⟨S.U.orthogonalProjection x,
    (sub_eq_zero.mp (h _ (S.U.sub_starProjection_mem_orthogonal x))).symm⟩

theorem invariant : Stable hσ S.Uᗮ := by
  intro x hx
  apply (S.U.mem_orthogonal _).mpr
  intro y hy
  exact ((green_symm hσ) y x).symm.trans
    ((S.U.mem_orthogonal _).mp hx _ (S.stable y hy))

theorem mode : ∃ y ∈ S.Uᗮ, ‖y‖ = 1 ∧ green hσ y = peak hσ S.Uᗮ • y := by
  obtain ⟨x,hx,hn⟩ := S.outside
  exact attain_peak hσ _ S.invariant S.U.isClosed_orthogonal hx hn

def vec := S.mode.choose

theorem vec_mem : S.vec ∈ S.Uᗮ := S.mode.choose_spec.1
theorem vec_norm : ‖S.vec‖ = 1 := S.mode.choose_spec.2.1
theorem vec_eq : green hσ S.vec = peak hσ S.Uᗮ • S.vec := S.mode.choose_spec.2.2

def step : Stage hσ where
  U := S.U ⊔ Submodule.span ℝ {S.vec}
  fin := by
    letI := S.fin
    infer_instance
  stable := by
    intro x hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_add,map_smul,S.vec_eq]
    exact Submodule.mem_sup.mpr ⟨_,S.stable u hu,_,Submodule.smul_mem _ _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton S.vec))),rfl⟩
end Stage

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ResolventOrder -/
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

def stage : ℕ → Stage hσ
  | 0 => ⟨⊥,inferInstance,by
      intro x hx
      rw [Submodule.mem_bot] at hx ⊢
      rw [hx,map_zero]⟩
  | n+1 => (stage n).step

def modeVec (n : ℕ) := (stage hσ n).vec
def rate (n : ℕ) := peak hσ (stage hσ n).Uᗮ

theorem mode_unit (n : ℕ) : ‖modeVec hσ n‖ = 1 := (stage hσ n).vec_norm

theorem mode_eq (n : ℕ) :
    green hσ (modeVec hσ n) = rate hσ n • modeVec hσ n := (stage hσ n).vec_eq

theorem rate_pos (n : ℕ) : 0 < rate hσ n :=
  peak_pos hσ _ (stage hσ n).vec_mem (norm_ne_zero_iff.mp
    ((mode_unit hσ n).trans_ne one_ne_zero))

theorem residual (x : H0) (n : ℕ) :
    x ∈ (stage hσ n).Uᗮ ↔ ∀ i < n, ⟪modeVec hσ i,x⟫_ℝ = 0 := by
  induction n with
  | zero => change x ∈ (⊥ : Submodule ℝ H0)ᗮ ↔ _
            simp
  | succ n ih =>
    change x ∈ ((stage hσ n).U ⊔ Submodule.span ℝ {modeVec hσ n})ᗮ ↔ _
    rw [← Submodule.inf_orthogonal,Submodule.mem_inf,ih,
      Submodule.mem_orthogonal_singleton_iff_inner_right,Nat.forall_lt_succ_right]

theorem mode_tail {i j : ℕ} (h : i ≤ j) :
    modeVec hσ j ∈ (stage hσ i).Uᗮ :=
  (residual hσ _ _).mpr fun t ht =>
    (residual hσ _ j).mp (stage hσ j).vec_mem t (ht.trans_le h)

theorem mode_orthonormal : Orthonormal ℝ (modeVec hσ) := by
  refine ⟨mode_unit hσ,?_⟩
  intro i j h
  rcases h.lt_or_gt with hij|hji
  · exact (residual hσ _ j).mp (mode_tail hσ le_rfl) i hij
  · exact inner_eq_zero_symm.mp ((residual hσ _ i).mp (mode_tail hσ le_rfl) j hji)

theorem rate_antitone : Antitone (rate hσ) := by
  intro i j hij
  have h := peak_le hσ _ (mode_tail hσ hij) (mode_unit hσ j)
  rw [mode_eq,real_inner_smul_left,real_inner_self_eq_norm_sq,mode_unit,one_pow,mul_one] at h
  exact h

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ResolventLower -/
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

theorem test_bound (u : Test) (r : ℝ) :
    energyForm u ≤ r * mass σ u ↔
    ‖into u‖^2 ≤ r * ⟪green hσ (into u),into u⟫_ℝ := by
  rw [energyForm,green_pair,real_inner_self_eq_norm_sq,weighted_mass,
    mul_left_comm r,le_inv_mul_iff₀ (by positivity : 0 < 2 * Real.pi)]

theorem residual_test {k : ℕ} (F : Plane k) (hf : Function.Injective F) :
    ∃ x, into (F x) ≠ 0 ∧ into (F x) ∈ (stage hσ k).Uᗮ := by
  let T : (Fin (k+1) → ℝ) →ₗ[ℝ] (Fin k → ℝ) := LinearMap.pi fun i =>
    (innerₗ H0 (modeVec hσ i.val)).comp (into.comp F)
  have h : ¬ Function.Injective T := by
    intro hi
    have hle := LinearMap.finrank_le_finrank_of_injective hi
    simp only [Module.finrank_pi,Fintype.card_fin] at hle
    omega
  rw [injective_iff_map_eq_zero] at h
  push Not at h
  obtain ⟨x,hx,hn⟩ := h
  refine ⟨x,fun he => hn (hf ((into_injective (he.trans (map_zero into).symm)).trans
    (map_zero F).symm)),(residual hσ _ _).mpr fun i hi => ?_⟩
  exact congrFun hx ⟨i,hi⟩

theorem reciprocal_le (k : ℕ) : (rate hσ k)⁻¹ ≤ minMax σ k := by
  apply le_csInf (levels_nonempty hσ k)
  intro r hr
  have hp := nonneg_level hσ hr
  obtain ⟨F,hf,h⟩ := hr
  obtain ⟨x,hn,hx⟩ := residual_test hσ F hf
  have he := ((test_bound hσ _ _).mp (h x)).trans
    (mul_le_mul_of_nonneg_left (peak_bound hσ _ hx) hp)
  rw [← mul_assoc] at he
  rw [inv_le_iff_one_le_mul₀ (rate_pos hσ k)]
  exact le_of_mul_le_mul_right (by rw [one_mul]; exact he)
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn))

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ResolventPlane -/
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

def frame (k : ℕ) (i : Fin (k+1)) := modeVec hσ i.val

theorem frame_orthonormal (k : ℕ) : Orthonormal ℝ (frame hσ k) :=
  (mode_orthonormal hσ).comp _ Fin.val_injective

theorem frame_coord {k : ℕ} (x : Fin (k+1) → ℝ) (i : Fin (k+1)) :
    ⟪frame hσ k i,Fintype.linearCombination ℝ (frame hσ k) x⟫_ℝ = x i := by
  rw [Fintype.linearCombination_apply,inner_sum]
  simp only [real_inner_smul_right,orthonormal_iff_ite.mp (frame_orthonormal hσ k),
    mul_ite,mul_zero,mul_one,Finset.sum_ite_eq,Finset.mem_univ,if_true]

theorem frame_bound {k : ℕ} (x : Fin (k+1) → ℝ) :
    let y := Fintype.linearCombination ℝ (frame hσ k) x
    rate hσ k * ‖y‖^2 ≤ ⟪green hσ y,y⟫_ℝ := by
  intro y
  have he : y = ∑ i, x i • frame hσ k i := Fintype.linearCombination_apply _ _ _
  rw [← real_inner_self_eq_norm_sq]
  have h₁ := congrArg (fun z => ⟪z,y⟫_ℝ) he
  have h₂ := congrArg (fun z => ⟪green hσ z,y⟫_ℝ) he
  dsimp only at h₁ h₂
  rw [h₁,h₂]
  rw [map_sum,sum_inner,sum_inner,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hi : green hσ (frame hσ k i) = rate hσ i.val • frame hσ k i := mode_eq hσ _
  rw [map_smul,hi,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,
    show ⟪frame hσ k i,y⟫_ℝ = x i from frame_coord hσ x i,mul_left_comm (x i)]
  exact mul_le_mul_of_nonneg_right (rate_antitone hσ (Nat.le_of_lt_succ i.isLt)) (mul_self_nonneg _)

theorem frame_strict {k : ℕ} {b : ℝ} (hb : (rate hσ k)⁻¹ < b)
    {x : Fin (k+1) → ℝ} (hx : x ≠ 0) :
    let y := Fintype.linearCombination ℝ (frame hσ k) x
    ‖y‖^2 < b * ⟪green hσ y,y⟫_ℝ := by
  intro y
  have hn : y ≠ 0 := fun he => hx
    ((frame_orthonormal hσ k).linearIndependent.fintypeLinearCombination_injective
      (he.trans (map_zero _).symm))
  have hp := rate_pos hσ k
  have hb' : 0 < b := (inv_pos.mpr hp).trans hb
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (frame_bound hσ x) hb'.le)
  rw [← mul_assoc]
  exact lt_mul_of_one_lt_left (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn))
    ((inv_lt_iff_one_lt_mul₀ hp).mp hb)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ResolventTube -/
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

def cone (b : ℝ) : Set H0 := {y | ‖y‖^2 < b * ⟪green hσ y,y⟫_ℝ}

theorem cone_open (b : ℝ) : IsOpen (cone hσ b) :=
  isOpen_lt (by fun_prop) (by fun_prop)

theorem cone_scale {b a : ℝ} {y : H0} (ha : a ≠ 0) (hy : y ∈ cone hσ b) :
    a • y ∈ cone hσ b := by
  change ‖y‖^2 < b * _ at hy
  change ‖a • y‖^2 < b * ⟪green hσ (a • y),a • y⟫_ℝ
  rw [map_smul,real_inner_smul_left,real_inner_smul_right,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs]
  exact (mul_lt_mul_of_pos_left hy (sq_pos_of_ne_zero ha)).trans_eq (by ring)

theorem approximate_frame {k : ℕ} {b : ℝ} (hb : (rate hσ k)⁻¹ < b) :
    ∃ F : Plane k, ∀ x ≠ 0, into (F x) ∈ cone hσ b := by
  let T : ((Fin (k+1) → H0) × (Fin (k+1) → ℝ)) → H0 :=
    fun p => Fintype.linearCombination ℝ p.1 p.2
  have hc : Continuous T := by
    simp only [T,Fintype.linearCombination_apply]
    fun_prop
  let S := sphere (0 : Fin (k+1) → ℝ) 1
  have hs : {frame hσ k} ×ˢ S ⊆ T ⁻¹' cone hσ b := by
    rintro ⟨v,x⟩ ⟨hv,hx⟩
    change v = frame hσ k at hv
    subst v
    exact frame_strict hσ hb (norm_ne_zero_iff.mp
      ((mem_sphere_zero_iff_norm.mp hx).trans_ne one_ne_zero))
  obtain ⟨U,V,hu,_,hU,hV,h⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) ((cone_open hσ b).preimage hc) hs
  have hd : DenseRange (fun v : Fin (k+1) → Test => fun i => into (v i)) :=
    DenseRange.piMap (f := fun _ : Fin (k+1) => ⇑into) (fun _ => dense_into)
  obtain ⟨v,hv⟩ := hd.exists_mem_open hu ⟨_,hU (mem_singleton _)⟩
  let F := Fintype.linearCombination ℝ v
  refine ⟨F,fun x hx => ?_⟩
  have hn := norm_ne_zero_iff.mpr hx
  have hx' : ‖x‖⁻¹ • x ∈ S := by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      inv_mul_cancel₀ hn]
  have hh : T ((fun i => into (v i)),‖x‖⁻¹ • x) ∈ cone hσ b := h ⟨hv,hV hx'⟩
  have he : T ((fun i => into (v i)),‖x‖⁻¹ • x) = ‖x‖⁻¹ • into (F x) := by
    simp only [T,F,map_smul,Fintype.linearCombination_apply,map_sum,Pi.smul_apply,
      Finset.smul_sum,smul_assoc]
  rw [he] at hh
  have hr := cone_scale hσ hn hh
  rwa [smul_inv_smul₀ hn] at hr

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ResolventEquality -/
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

theorem level_of_gt {k : ℕ} {b : ℝ} (hb : (rate hσ k)⁻¹ < b) :
    b ∈ levels σ k := by
  obtain ⟨F,hF⟩ := approximate_frame hσ hb
  refine ⟨F,?_,?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hn
    have hh := hF x hn
    rw [hx,map_zero] at hh
    simp [cone] at hh
  · intro x
    rw [test_bound hσ]
    by_cases hx : x = 0
    · simp [hx]
    · exact le_of_lt (hF x hx)

/-- The form-core min-max values are exactly the inverse Green rates. -/
theorem minMax_eq (k : ℕ) : minMax σ k = (rate hσ k)⁻¹ := by
  apply le_antisymm _ (reciprocal_le hσ k)
  exact le_of_forall_gt_imp_ge_of_dense fun b hb => csInf_le
    (show BddBelow (levels σ k) from ⟨0,fun _ hr => nonneg_level hσ hr⟩)
    (level_of_gt hσ hb)

theorem mode_weak (k : ℕ) : weakMode hσ (minMax σ k) (modeVec hσ k) := by
  rw [weak_iff,minMax_eq hσ,mode_eq,inv_smul_smul₀ (rate_pos hσ k).ne']
  exact ⟨norm_ne_zero_iff.mp ((mode_unit hσ k).trans_ne one_ne_zero),rfl⟩

theorem rate_zero : Tendsto (rate hσ) atTop (𝓝 0) := by
  obtain ⟨c,hc,h⟩ := growth hσ
  have ht : Tendsto (fun k : ℕ => minMax σ k) atTop atTop := by
    apply tendsto_atTop_mono h
    apply Tendsto.const_mul_atTop hc
    exact tendsto_atTop_mono (fun k => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  exact ht.inv_tendsto_atTop.congr' (Eventually.of_forall fun i =>
    show (minMax σ i)⁻¹ = rate hσ i by rw [minMax_eq hσ,inv_inv])

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ResolventBasis -/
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

theorem modes_complete (u : H0) (h : ∀ i, ⟪modeVec hσ i,u⟫_ℝ = 0) : u = 0 := by
  by_contra hn
  have hl := (rate_zero hσ).mul_const (‖u‖^2)
  rw [zero_mul] at hl
  exact (green_pos hσ hn).not_ge (ge_of_tendsto hl (Eventually.of_forall fun n =>
    peak_bound hσ _ ((residual hσ u n).mpr fun i _ => h i)))

theorem mode_perp : (Submodule.span ℝ (range (modeVec hσ)))ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  rw [Submodule.mem_bot]
  exact (modes_complete hσ x fun i =>
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (mem_range_self i)) hx)

def modeBasis : HilbertBasis ℕ ℝ H0 :=
  HilbertBasis.mkOfOrthogonalEqBot (mode_orthonormal hσ) (mode_perp hσ)

theorem mode_basis_coe : ⇑(modeBasis hσ) = modeVec hσ :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

theorem mode_expansion (u : H0) : HasSum
    (fun i => ⟪modeVec hσ i,u⟫_ℝ • modeVec hσ i) u := by
  simpa only [HilbertBasis.repr_apply_apply,mode_basis_coe] using (modeBasis hσ).hasSum_repr u

theorem mode_coord (u : H0) (i : ℕ) :
    ⟪modeVec hσ i,green hσ u⟫_ℝ = (minMax σ i)⁻¹ * ⟪modeVec hσ i,u⟫_ℝ := by
  have he : ⟪green hσ (modeVec hσ i),u⟫_ℝ = ⟪modeVec hσ i,green hσ u⟫_ℝ :=
    green_symm hσ _ _
  rw [← he,mode_eq,real_inner_smul_left,minMax_eq hσ,inv_inv]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ResolventSupport -/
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

/-- The weak solution subspace, including zero. -/
def solutions (r : ℝ) : Submodule ℝ H0 :=
  LinearMap.ker (LinearMap.id - r • (green hσ).toLinearMap)

theorem mem_solutions (r : ℝ) (u : H0) :
    u ∈ solutions hσ r ↔ u = r • green hσ u := by
  rw [solutions,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
  rfl

theorem supported {r : ℝ} {u : H0} (hu : u ∈ solutions hσ r) {i : ℕ}
    (hi : minMax σ i ≠ r) : ⟪modeVec hσ i,u⟫_ℝ = 0 := by
  have he := congrArg (fun z => ⟪modeVec hσ i,z⟫_ℝ) ((mem_solutions hσ _ _).mp hu)
  dsimp only at he
  rw [real_inner_smul_right,mode_coord,← mul_assoc,← div_eq_mul_inv] at he
  by_contra h
  apply hi
  exact ((div_eq_one_iff_eq (minMax_pos hσ i).ne').mp
    (mul_right_cancel₀ h (he.symm.trans (one_mul _).symm))).symm

theorem spectrum_iff (r : ℝ) :
    (∃ u, weakMode hσ r u) ↔ r ∈ range (minMax σ) := by
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨hn,he⟩ := (weak_iff hσ _ _).mp hu
    by_contra h
    exact hn (modes_complete hσ u fun i => supported hσ ((mem_solutions hσ _ _).mpr he)
      (fun hh => h ⟨i,hh⟩))
  · rintro ⟨i,rfl⟩
    exact ⟨_,mode_weak hσ i⟩

include hσ in
theorem finite_indices (r : ℝ) : {i | minMax σ i = r}.Finite := by
  obtain ⟨c,hc,h⟩ := growth hσ
  obtain ⟨n,hn⟩ := exists_nat_gt (r/c)
  apply (Set.finite_Iio n).subset
  intro i hi
  change minMax σ i = r at hi
  have he := (h i).trans_eq hi
  rw [mul_comm,← le_div_iff₀ hc] at he
  exact_mod_cast (show (i : ℝ) < n from lt_trans (lt_add_one _) (he.trans_lt hn))

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ResolventMultiplicity -/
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

def cluster (σ : ℂ → ℝ) (r : ℝ) := {i | minMax σ i = r}

def clusterVec (r : ℝ) (i : cluster σ r) := modeVec hσ i.val

theorem solutions_eq_span (r : ℝ) :
    solutions hσ r = Submodule.span ℝ (range (clusterVec hσ r)) := by
  apply le_antisymm
  · intro u hu
    let t := (finite_indices hσ r).toFinset
    have he : u = ∑ i ∈ t, ⟪modeVec hσ i,u⟫_ℝ • modeVec hσ i := by
      refine (mode_expansion hσ u).tsum_eq.symm.trans ?_
      apply tsum_eq_sum
      intro i hi
      rw [supported hσ hu (fun e => hi ((finite_indices hσ r).mem_toFinset.mpr e)),zero_smul]
    rw [he]
    apply Submodule.sum_mem
    intro i hi
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨i,(finite_indices hσ r).mem_toFinset.mp hi⟩,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have he : minMax σ i.val = r := i.property
    have hh (n : ℕ) (hn : minMax σ n = r) : modeVec hσ n ∈ solutions hσ r := by
      rw [mem_solutions,← hn]
      exact ((weak_iff hσ _ _).mp (mode_weak hσ n)).2
    exact hh _ he

theorem solutions_finite (r : ℝ) : FiniteDimensional ℝ (solutions hσ r) := by
  letI : Fintype (cluster σ r) := (finite_indices hσ r).fintype
  rw [solutions_eq_span]
  exact FiniteDimensional.span_of_finite ℝ (finite_range _)

/-- Zero-based enumeration repeats each weak eigenvalue exactly as often
as the dimension of its solution space. -/
theorem multiplicity (r : ℝ) :
    Module.finrank ℝ (solutions hσ r) = Nat.card (cluster σ r) := by
  letI : Fintype (cluster σ r) := (finite_indices hσ r).fintype
  have hi : LinearIndependent ℝ (clusterVec hσ r) :=
    (mode_orthonormal hσ).linearIndependent.comp _ Subtype.val_injective
  rw [solutions_eq_span,finrank_span_eq_card hi,Nat.card_eq_fintype_card]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ResolventArea -/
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

theorem weighted_coord (i j : ℕ) :
    ⟪weighted hσ (modeVec hσ i),weighted hσ (modeVec hσ j)⟫_ℝ =
      2 * Real.pi * rate hσ i * (if i = j then 1 else 0) := by
  have hh := green_pair hσ (modeVec hσ i) (modeVec hσ j)
  rw [mode_eq,real_inner_smul_left,orthonormal_iff_ite.mp (mode_orthonormal hσ)] at hh
  rw [mul_assoc (2 * Real.pi),hh,mul_inv_cancel_left₀ (by positivity : 2 * Real.pi ≠ 0)]

def unitMode (i : ℕ) := (Real.sqrt (2 * Real.pi * rate hσ i))⁻¹ • modeVec hσ i

/-- Normalized area eigenfunctions transported to Lebesgue L² by multiplication
by the square root of the conformal weight, with zero extension. -/
def areaMode (i : ℕ) := weighted hσ (unitMode hσ i)

theorem unit_weak (i : ℕ) : weakMode hσ (minMax σ i) (unitMode hσ i) := by
  have hp : 0 < 2 * Real.pi * rate hσ i := by have := rate_pos hσ i; positivity
  obtain ⟨hn,he⟩ := (weak_iff hσ _ _).mp (mode_weak hσ i)
  rw [weak_iff,unitMode,map_smul,smul_comm (minMax σ i)]
  exact ⟨smul_ne_zero (by positivity) hn,congrArg (_ • ·) he⟩

theorem area_orthonormal : Orthonormal ℝ (areaMode hσ) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [areaMode,areaMode,unitMode,unitMode,map_smul,map_smul,real_inner_smul_left,
    real_inner_smul_right,weighted_coord]
  split
  · subst j
    have hp : 0 < 2 * Real.pi * rate hσ i := by have := rate_pos hσ i; positivity
    rw [mul_one,← mul_assoc,← mul_inv,← sq,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  · simp

theorem area_total {g : Plain} (h : ∀ i, ⟪areaMode hσ i,g⟫_ℝ = 0) (u : H0) :
    ⟪weighted hσ u,g⟫_ℝ = 0 := by
  have he : (weighted hσ).adjoint g = 0 := by
    apply modes_complete hσ
    intro i
    have hh := h i
    rw [areaMode,unitMode,map_smul,real_inner_smul_left] at hh
    rw [ContinuousLinearMap.adjoint_inner_right]
    have := rate_pos hσ i
    exact (mul_eq_zero.mp hh).resolve_left (by positivity)
  rw [← ContinuousLinearMap.adjoint_inner_right,he,inner_zero_right]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ResolventDisk -/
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

theorem test_read (f : Test) (g : Plain) :
    ⟪weighted hσ (into f),g⟫_ℝ = ∫ z, f.val z • (multiply hσ g) z := by
  rw [weighted,ContinuousLinearMap.comp_apply,toL2_into,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiply_ae hσ (values f),multiply_ae hσ g,values_ae f] with z h₁ h₂ h₃
  change ⟪multiply hσ (values f) z,g z⟫_ℝ = _
  rw [h₁,h₂,h₃,RCLike.inner_apply',smul_eq_mul]
  simp
  ring

theorem area_detect (g : Plain) :
    (∀ i, ⟪areaMode hσ i,g⟫_ℝ = 0) ↔ ∀ᵐ z ∂volume, z ∈ D → g z = 0 := by
  constructor
  · intro h
    have he : ∀ᵐ z ∂volume, z ∈ D → multiply hσ g z = 0 := by
      apply isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (((Lp.memLp (multiply hσ g)).locallyIntegrable (by norm_num)).locallyIntegrableOn D)
      intro f hf _ hs
      exact (test_read hσ ⟨f,hf,hs⟩ g).symm.trans (area_total hσ h _)
    filter_upwards [he,multiply_ae hσ g] with z hz he'
    intro hD
    exact (mul_eq_zero.mp (he'.symm.trans (hz hD))).resolve_left (root_pos _ _).ne'
  · intro h i
    have he : (fun u => ⟪weighted hσ u,g⟫_ℝ) = (fun _ => (0:ℝ)) := by
      apply dense_into.equalizer (by fun_prop) continuous_const
      funext f
      simp only [Function.comp_apply,test_read]
      apply integral_eq_zero_of_ae
      filter_upwards [h,multiply_ae hσ g] with z hz he'
      rw [he',Pi.zero_apply]
      by_cases hd : z ∈ D
      · rw [hz hd,mul_zero,smul_zero]
      · rw [image_eq_zero_of_notMem_tsupport (fun hh => hd (inside f hh)),zero_smul]
    exact congrFun he (unitMode hσ i)

end DiskDet.Sobolev.DirichletHeat

end
end
