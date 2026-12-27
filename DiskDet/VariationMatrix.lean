import DiskDet.ResolventDisk
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! ## ResolventSupportDisk -/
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

def diskSpace := (Submodule.span ℝ (range (areaMode hσ))).topologicalClosure

theorem area_mem (i : ℕ) : areaMode hσ i ∈ diskSpace hσ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self i))

theorem perp_disk (g : Plain) :
    g ∈ (diskSpace hσ)ᗮ ↔ ∀ᵐ z ∂volume, z ∈ D → g z = 0 := by
  rw [← area_detect hσ]
  constructor
  · exact fun h i => Submodule.inner_right_of_mem_orthogonal (area_mem hσ i) h
  · intro h
    rw [diskSpace,Submodule.orthogonal_closure,Submodule.mem_orthogonal']
    have he : Submodule.span ℝ (range (areaMode hσ)) ≤ LinearMap.ker (innerₗ Plain g) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact LinearMap.mem_ker.mpr ((real_inner_comm _ _).trans (h i))
    exact fun _ hx => LinearMap.mem_ker.mp (he hx)

theorem disk_support (f : Plain) :
    f ∈ diskSpace hσ ↔ ∀ᵐ z ∂volume, z ∉ D → f z = 0 := by
  have hc : (diskSpace hσ)ᗮᗮ = diskSpace hσ := by
    rw [diskSpace,Submodule.orthogonal_closure,Submodule.orthogonal_orthogonal_eq_closure]
  constructor
  · intro hf
    let hm := (Lp.memLp f).indicator (show MeasurableSet Dᶜ from measurableSet_ball.compl)
    let g := hm.toLp _
    have hg : ⇑g =ᵐ[volume] Dᶜ.indicator f := hm.coeFn_toLp
    have hp : g ∈ (diskSpace hσ)ᗮ := by
      apply (perp_disk hσ _).mpr
      filter_upwards [hg] with z hz
      exact fun he => hz.trans (indicator_of_notMem (notMem_compl_iff.mpr he) _)
    have he : ⟪g,g⟫_ℝ = ⟪f,g⟫_ℝ := by
      rw [L2.inner_def,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hg] with z hz
      by_cases hd : z ∈ Dᶜ
      · rw [hz,indicator_of_mem hd]
      · rw [hz,indicator_of_notMem hd,inner_zero_right,inner_zero_right]
    have hz := inner_self_eq_zero.mp (he.trans (Submodule.inner_right_of_mem_orthogonal hf hp))
    rw [hz] at hg
    filter_upwards [hg,Lp.coeFn_zero ℝ 2 (volume : Measure ℂ)] with z he h₀
    intro hd
    exact (indicator_of_mem (show z ∈ Dᶜ from hd) f).symm.trans (he.symm.trans h₀)
  · intro hf
    rw [← hc,Submodule.mem_orthogonal]
    intro g hg
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [hf,(perp_disk hσ g).mp hg] with z h₁ h₂
    rw [Pi.zero_apply]
    by_cases hd : z ∈ D
    · rw [h₂ hd,inner_zero_left]
    · rw [h₁ hd,inner_zero_right]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ResolventLebesgue -/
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

instance diskSpace_complete : CompleteSpace (diskSpace hσ) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

def diskMode (i : ℕ) : diskSpace hσ := ⟨areaMode hσ i,area_mem hσ i⟩

theorem disk_orthonormal : Orthonormal ℝ (diskMode hσ) :=
  orthonormal_iff_ite.mpr fun i j => orthonormal_iff_ite.mp (area_orthonormal hσ) i j

theorem disk_total : (Submodule.span ℝ (range (diskMode hσ)))ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro g hg
  have hh : g.val ∈ (diskSpace hσ)ᗮ := by
    rw [perp_disk,← area_detect hσ]
    intro i
    change ⟪diskMode hσ i,g⟫_ℝ = 0
    exact Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (show diskMode hσ i ∈ range (diskMode hσ) from ⟨i,rfl⟩)) hg
  rw [Submodule.mem_bot]
  exact Subtype.ext (inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal
    g.property hh))

def diskBasis : HilbertBasis ℕ ℝ (diskSpace hσ) :=
  HilbertBasis.mkOfOrthogonalEqBot (disk_orthonormal hσ) (disk_total hσ)

theorem disk_basis_coe : ⇑(diskBasis hσ) = diskMode hσ :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

theorem area_expansion (f : Plain) (hf : ∀ᵐ z ∂volume, z ∉ D → f z = 0) :
    HasSum (fun i => ⟪areaMode hσ i,f⟫_ℝ • areaMode hσ i) f := by
  let g : diskSpace hσ := ⟨f,(disk_support hσ f).mpr hf⟩
  have h := (diskBasis hσ).hasSum_repr g
  simp only [HilbertBasis.repr_apply_apply,disk_basis_coe] at h
  exact h.mapL (diskSpace hσ).subtypeL

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## EvolutionOperator -/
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

abbrev Area (h : ContinuousOn σ (closedBall 0 1)) := ↥(diskSpace h)

local instance instReal : NormedSpace ℝ (Area hσ) :=
  SubmoduleClass.toNormedSpace (diskSpace hσ)

def projection (i : ℕ) : Area hσ →L[ℝ] Area hσ :=
  (innerSL ℝ (diskMode hσ i)).smulRight (diskMode hσ i)

theorem projection_norm (i : ℕ) : ‖projection hσ i‖ = 1 := by
  rw [projection,ContinuousLinearMap.norm_smulRight_apply,innerSL_apply_norm,
    (disk_orthonormal hσ).norm_eq_one,one_mul]

theorem projection_apply (i : ℕ) (u : Area hσ) :
    projection hσ i u = ⟪diskMode hσ i,u⟫_ℝ • diskMode hσ i := rfl

def evolutionTerm (t : ℝ) (i : ℕ) : Area hσ →L[ℝ] Area hσ :=
  Real.exp (-t * minMax σ i) • projection hσ i

def evolution (t : ℝ) : Area hσ →L[ℝ] Area hσ := ∑' i, evolutionTerm hσ t i

theorem norm_evolutionTerm (t : ℝ) (i : ℕ) :
    ‖evolutionTerm hσ t i‖ = Real.exp (-t * minMax σ i) := by
  rw [evolutionTerm,norm_smul,projection_norm,mul_one,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

theorem evolution_absolute {t : ℝ} (ht : 0 < t) :
    HasSum (fun i => ‖evolutionTerm hσ t i‖) (heat σ t) := by
  obtain ⟨_,_,h⟩ := geometric_majorant hσ
  simp only [norm_evolutionTerm]
  exact (h t ht).1.hasSum

theorem evolution_apply {t : ℝ} (ht : 0 < t) (u : Area hσ) :
    HasSum (fun i => Real.exp (-t * minMax σ i) • (⟪diskMode hσ i,u⟫_ℝ • diskMode hσ i))
      (evolution hσ t u) := by
  have hs : Summable (evolutionTerm hσ t) :=
    (evolution_absolute hσ ht).summable.of_norm
  exact hs.hasSum.mapL (ContinuousLinearMap.apply ℝ (Area hσ) u)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## EvolutionAction -/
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

local instance areaReal : NormedSpace ℝ (Area hσ) :=
  SubmoduleClass.toNormedSpace (diskSpace hσ)

theorem evolution_coord {t : ℝ} (ht : 0 < t) (u : Area hσ) (j : ℕ) :
    ⟪diskMode hσ j,evolution hσ t u⟫_ℝ =
      Real.exp (-t * minMax σ j) * ⟪diskMode hσ j,u⟫_ℝ := by
  have h := (evolution_apply hσ ht u).mapL (innerSL ℝ (diskMode hσ j))
  simp only [innerSL_apply,real_inner_smul_right,orthonormal_iff_ite.mp (disk_orthonormal hσ)] at h
  rw [← h.tsum_eq,tsum_eq_single j]
  · simp
  · intro i hi
    simp [Ne.symm hi]

theorem by_coords {u v : Area hσ} (h : ∀ i, ⟪diskMode hσ i,u⟫_ℝ = ⟪diskMode hσ i,v⟫_ℝ) :
    u = v := by
  apply (diskBasis hσ).repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,disk_basis_coe]
  exact h i

theorem evolution_mode {t : ℝ} (ht : 0 < t) (j : ℕ) :
    evolution hσ t (diskMode hσ j) = Real.exp (-t * minMax σ j) • diskMode hσ j := by
  apply by_coords hσ
  intro i
  rw [evolution_coord hσ ht,real_inner_smul_right,orthonormal_iff_ite.mp (disk_orthonormal hσ)]
  split
  · subst j; rfl
  · simp

theorem evolution_add {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    evolution hσ (t+s) = (evolution hσ t).comp (evolution hσ s) := by
  apply ContinuousLinearMap.ext
  intro u
  apply by_coords hσ
  intro i
  rw [ContinuousLinearMap.comp_apply,evolution_coord hσ (add_pos ht hs),
    evolution_coord hσ ht,evolution_coord hσ hs,← mul_assoc,← Real.exp_add,neg_add,add_mul]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## EvolutionDiagonal -/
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

local instance normedArea : NormedSpace ℝ (Area hσ) :=
  SubmoduleClass.toNormedSpace (diskSpace hσ)

theorem evolution_diagonal {t : ℝ} (ht : 0 < t) (u : Area hσ) :
    HasSum (fun i => Real.exp (-t * minMax σ i) * ⟪diskMode hσ i,u⟫_ℝ^2)
      ⟪u,evolution hσ t u⟫_ℝ := by
  have h := (evolution_apply hσ ht u).mapL (innerSL ℝ u)
  simp only [innerSL_apply,real_inner_smul_right] at h
  convert h using 1
  funext i
  rw [sq,real_inner_comm u]

theorem evolution_nonneg {t : ℝ} (ht : 0 < t) (u : Area hσ) :
    0 ≤ ⟪u,evolution hσ t u⟫_ℝ := by
  rw [← (evolution_diagonal hσ ht u).tsum_eq]
  exact tsum_nonneg fun i => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

theorem parseval_area {ι : Type*} (b : HilbertBasis ι ℝ (Area hσ)) (u : Area hσ) :
    HasSum (fun j => ⟪u,b j⟫_ℝ^2) (‖u‖^2) := by
  rw [← real_inner_self_eq_norm_sq]
  convert b.hasSum_inner_mul_inner u u using 1
  funext j
  rw [sq,real_inner_comm u]

theorem diagonal_row {ι : Type*} (b : HilbertBasis ι ℝ (Area hσ)) (t : ℝ) (i : ℕ) :
    HasSum (fun j => Real.exp (-t * minMax σ i) * ⟪diskMode hσ i,b j⟫_ℝ^2)
      (Real.exp (-t * minMax σ i)) := by
  simpa only [(disk_orthonormal hσ).norm_eq_one,one_pow,mul_one] using
    (parseval_area hσ b (diskMode hσ i)).mul_left (Real.exp (-t * minMax σ i))

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## EvolutionTrace -/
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

/-- Trace identity in every orthonormal basis of the L² disk. -/
theorem trace_heat {ι : Type*} (b : HilbertBasis ι ℝ (Area hσ)) {t : ℝ} (ht : 0 < t) :
    HasSum (fun j => ⟪b j,evolution hσ t (b j)⟫_ℝ) (heat σ t) := by
  let f : ℕ × ι → ℝ := fun p => Real.exp (-t * minMax σ p.1) *
    ⟪diskMode hσ p.1,b p.2⟫_ℝ^2
  have hn : 0 ≤ f := fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hs : HasSum (fun i => Real.exp (-t * minMax σ i)) (heat σ t) := by
    simpa only [norm_evolutionTerm] using evolution_absolute hσ ht
  have hf : Summable f := by
    apply (summable_prod_of_nonneg hn).mpr
    refine ⟨fun i => (diagonal_row hσ b t i).summable,hs.summable.congr fun i => ?_⟩
    exact (diagonal_row hσ b t i).tsum_eq.symm
  have he := (hf.hasSum.prod_fiberwise (diagonal_row hσ b t)).unique hs
  have hh : HasSum f (heat σ t) := he ▸ hf.hasSum
  exact ((Equiv.prodComm ι ℕ).hasSum_iff.mpr hh).prod_fiberwise
    fun j => evolution_diagonal hσ ht (b j)

theorem trace_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ {ι : Type} (b : HilbertBasis ι ℝ (Area hσ)),
     0 < ∑' j, ⟪b j,evolution hσ t (b j)⟫_ℝ ∧
       (∑' j, ⟪b j,evolution hσ t (b j)⟫_ℝ) ≤ C / t := by
  obtain ⟨C,hC,h⟩ := heat_bound hσ
  refine ⟨C,hC,fun t ht _ b => ?_⟩
  rw [(trace_heat hσ b ht).tsum_eq]
  exact h t ht

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## EvolutionInitial -/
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

theorem energy_parseval (u : Area hσ) :
    HasSum (fun i => ⟪diskMode hσ i,u⟫_ℝ^2) (‖u‖^2) := by
  have h := parseval_area hσ (diskBasis hσ) u
  rw [disk_basis_coe] at h
  exact h.congr_fun fun i => by rw [real_inner_comm u]

theorem evolution_contract {t : ℝ} (ht : 0 < t) (u : Area hσ) :
    ‖evolution hσ t u‖ ≤ ‖u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← (energy_parseval hσ _).tsum_eq,← (energy_parseval hσ u).tsum_eq]
  apply Summable.tsum_le_tsum _ (energy_parseval hσ _).summable (energy_parseval hσ _).summable
  intro i
  rw [evolution_coord hσ ht,mul_pow]
  have h : Real.exp (-t * minMax σ i) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (minMax_pos hσ i).le)
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (Real.exp_pos _).le h)

theorem evolution_initial (u : Area hσ) :
    Tendsto (fun t => evolution hσ t u) (𝓝[>] (0:ℝ)) (𝓝 u) := by
  let f := fun (t : ℝ) (i : ℕ) => ⟪diskMode hσ i,evolution hσ t u - u⟫_ℝ^2
  have hf (i : ℕ) : Tendsto (fun t => f t i) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := (((show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).neg.mul_const (minMax σ i)).rexp.sub_const 1)
    have he := (h.mul_const ⟪diskMode hσ i,u⟫_ℝ).pow 2
    simp only [neg_zero,zero_mul,Real.exp_zero,sub_self,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow] at he
    apply he.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    dsimp only [f]
    rw [inner_sub_right,evolution_coord hσ ht,sub_mul,one_mul]
  have hb : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, ‖f t i‖ ≤ ⟪diskMode hσ i,u⟫_ℝ^2 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    intro i
    have he : Real.exp (-t * minMax σ i) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (show 0 < t from ht).le)
        (minMax_pos hσ i).le)
    dsimp only [f]
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),inner_sub_right,evolution_coord hσ ht,
      ← sub_one_mul,mul_pow]
    apply mul_le_of_le_one_left (sq_nonneg _)
    nlinarith [Real.exp_pos (-t * minMax σ i)]
  have hh := tendsto_tsum_of_dominated_convergence (f := f)
    (energy_parseval hσ u).summable hf hb
  simp only [tsum_zero] at hh
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := hh.sqrt
  rw [Real.sqrt_zero] at ht
  exact ht.congr' (Eventually.of_forall fun t => by
    rw [show ∑' i, f t i = _ from (energy_parseval hσ (evolution hσ t u - u)).tsum_eq,
      Real.sqrt_sq (norm_nonneg _)])

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## EvolutionDerivative -/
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

local instance realDiff : NormedSpace ℝ (Area hσ) :=
  SubmoduleClass.toNormedSpace (diskSpace hσ)

def velocityTerm (u : Area hσ) (i : ℕ) (t : ℝ) : Area hσ :=
  (-minMax σ i * Real.exp (-t * minMax σ i)) • projection hσ i u

theorem velocity_bound (u : Area hσ) (i : ℕ) {a t : ℝ} (h : a ≤ t) :
    ‖velocityTerm hσ u i t‖ ≤ minMax σ i * Real.exp (-a * minMax σ i) * ‖u‖ := by
  have hp := minMax_pos hσ i
  rw [velocityTerm,norm_smul,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos hp,
    abs_of_pos (Real.exp_pos _)]
  have hu := (projection hσ i).le_opNorm u
  rw [projection_norm,one_mul] at hu
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg h) hp.le)) hp.le) hu (norm_nonneg _) (by positivity)

theorem derivative_term (u : Area hσ) (i : ℕ) (t : ℝ) :
    HasDerivAt (fun s => evolutionTerm hσ s i u) (velocityTerm hσ u i t) t := by
  have h := (((hasDerivAt_id' t).neg.mul_const (minMax σ i)).exp).smul_const
    (projection hσ i u)
  simpa only [evolutionTerm,velocityTerm,ContinuousLinearMap.smul_apply,
    neg_one_mul,mul_comm (Real.exp _)] using h

theorem evolution_derivative (u : Area hσ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => evolution hσ s u) (∑' i, velocityTerm hσ u i t) t := by
  let g := fun (i : ℕ) (s : ℝ) => evolutionTerm hσ s i u
  have h₀ : ∀ s : ℝ, 0 < s → HasSum (fun i => g i s) (evolution hσ s u) :=
    fun _ hs => evolution_apply hσ hs u
  have h := hasDerivAt_tsum_of_isPreconnected (g := g) (g' := velocityTerm hσ u)
    ((heat_derivative hσ (half_pos ht)).2.summable.mul_right ‖u‖)
    (isOpen_Ioi (a := t/2)) isPreconnected_Ioi (fun i y _ => derivative_term hσ u i y)
    (fun i _ hy => velocity_bound hσ u i (le_of_lt hy))
    (show t ∈ Ioi (t/2) from half_lt_self ht) (h₀ t ht).summable (half_lt_self ht)
  exact h.congr_of_eventuallyEq (eventually_gt_nhds ht |>.mono fun s hs => (h₀ s hs).tsum_eq.symm)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## EvolutionPoisson -/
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

/-- Energy solution for a source in the transported area space. -/
def poisson (g : Area hσ) := (2 * Real.pi)⁻¹ • (weighted hσ).adjoint g.val

theorem poisson_weak (g : Area hσ) (v : H0) :
    2 * Real.pi * ⟪poisson hσ g,v⟫_ℝ = ⟪g.val,weighted hσ v⟫_ℝ := by
  rw [poisson,real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left,
    mul_inv_cancel_left₀ (by positivity : 2 * Real.pi ≠ 0)]

theorem unit_pair (i : ℕ) (v : H0) :
    2 * Real.pi * ⟪unitMode hσ i,v⟫_ℝ =
      minMax σ i * ⟪areaMode hσ i,weighted hσ v⟫_ℝ := by
  have h := ((weak_iff hσ _ _).mp (unit_weak hσ i)).2
  have he := congrArg (fun x => ⟪x,v⟫_ℝ) h
  dsimp only at he
  rw [real_inner_smul_left,green_pair,mul_left_comm] at he
  rw [he,mul_inv_cancel_left₀ (by positivity : 2 * Real.pi ≠ 0)]
  rfl

theorem poisson_coord (i : ℕ) (g : Area hσ) :
    minMax σ i * ⟪areaMode hσ i,weighted hσ (poisson hσ g)⟫_ℝ =
      ⟪diskMode hσ i,g⟫_ℝ := by
  rw [← unit_pair,real_inner_comm (poisson hσ g),poisson_weak,real_inner_comm]
  rfl

theorem weighted_mem (v : H0) : weighted hσ v ∈ diskSpace hσ := by
  have hc : (diskSpace hσ)ᗮᗮ = diskSpace hσ := by
    rw [diskSpace,Submodule.orthogonal_closure,Submodule.orthogonal_orthogonal_eq_closure]
  rw [← hc,Submodule.mem_orthogonal']
  exact fun g hg => area_total hσ ((area_detect hσ _).mpr ((perp_disk hσ _).mp hg)) v

theorem poisson_identify (u g : Area hσ)
    (h : ∀ i, minMax σ i * ⟪diskMode hσ i,u⟫_ℝ = ⟪diskMode hσ i,g⟫_ℝ) :
    weighted hσ (poisson hσ g) = u.val := by
  let v : Area hσ := ⟨_,weighted_mem hσ (poisson hσ g)⟩
  have he : v = u := by
    apply by_coords hσ
    intro i
    exact mul_left_cancel₀ (minMax_pos hσ i).ne' ((poisson_coord hσ i g).trans (h i).symm)
  exact congrArg Subtype.val he

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## EvolutionEquation -/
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

local instance areaEquation : NormedSpace ℝ (Area hσ) :=
  SubmoduleClass.toNormedSpace (diskSpace hσ)

/-- A Dirichlet heat trajectory with L² initial value and strong time derivative
at positive times. Energy tests impose the spatial equation. -/
def heatSolution (u : Area hσ) (w : ℝ → Area hσ) : Prop :=
  Tendsto w (𝓝[>] (0:ℝ)) (𝓝 u) ∧ ∀ t : ℝ, 0 < t →
    ∃ (g : Area hσ) (v : H0), HasDerivAt w g t ∧ weighted hσ v = (w t).val ∧
      ∀ f : H0, 2 * Real.pi * ⟪v,f⟫_ℝ + ⟪g.val,weighted hσ f⟫_ℝ = 0

theorem coord_derivative {w : ℝ → Area hσ} {t : ℝ} {g : Area hσ}
    (h : HasDerivAt w g t) (i : ℕ) :
    HasDerivAt (fun s => ⟪diskMode hσ i,w s⟫_ℝ) ⟪diskMode hσ i,g⟫_ℝ t := by
  simpa only [inner_zero_left,add_zero] using
    (hasDerivAt_const t (diskMode hσ i)).inner ℝ h

theorem evolution_velocity (u : Area hσ) {t : ℝ} (ht : 0 < t) (i : ℕ) :
    minMax σ i * ⟪diskMode hσ i,evolution hσ t u⟫_ℝ =
      ⟪diskMode hσ i,-(∑' j, velocityTerm hσ u j t)⟫_ℝ := by
  have h := coord_derivative hσ (evolution_derivative hσ u ht) i
  have he := (((hasDerivAt_id' t).neg.mul_const (minMax σ i)).exp).mul_const
    ⟪diskMode hσ i,u⟫_ℝ
  have hv := h.unique (he.congr_of_eventuallyEq ((eventually_gt_nhds ht).mono
    fun s hs => evolution_coord hσ hs u i))
  rw [inner_neg_right,hv,evolution_coord hσ ht]
  simp only [Pi.neg_apply]
  ring

theorem solves_heat (u : Area hσ) : heatSolution hσ u (fun s => evolution hσ s u) := by
  refine ⟨evolution_initial hσ u,fun t ht => ?_⟩
  let g := ∑' j, velocityTerm hσ u j t
  refine ⟨g,poisson hσ (-g),evolution_derivative hσ u ht,
    poisson_identify hσ _ _ (evolution_velocity hσ u ht),fun f => ?_⟩
  rw [poisson_weak,Submodule.coe_neg,inner_neg_left,neg_add_cancel]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## EvolutionUnique -/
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

local instance areaUniq : NormedSpace ℝ (Area hσ) :=
  SubmoduleClass.toNormedSpace (diskSpace hσ)

variable {u : Area hσ} {w : ℝ → Area hσ}

theorem solution_scalar (h : heatSolution hσ u w) (i : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ⟪diskMode hσ i,w s⟫_ℝ)
      (-minMax σ i * ⟪diskMode hσ i,w t⟫_ℝ) t := by
  obtain ⟨g,v,hg,he,hv⟩ := h.2 t ht
  have hy := hv (unitMode hσ i)
  rw [real_inner_comm (unitMode hσ i),unit_pair,he,real_inner_comm (weighted hσ (unitMode hσ i))] at hy
  change minMax σ i * ⟪diskMode hσ i,w t⟫_ℝ + ⟪diskMode hσ i,g⟫_ℝ = 0 at hy
  rw [neg_mul,← eq_neg_of_add_eq_zero_right hy]
  exact coord_derivative hσ hg i

theorem integrating_factor {a b : ℝ} {f : ℝ → ℝ} (h₀ : Tendsto f (𝓝[>] 0) (𝓝 b))
    (hd : ∀ t, 0 < t → HasDerivAt f (-a * f t) t) {t : ℝ} (ht : 0 < t) :
    f t = Real.exp (-t * a) * b := by
  let F (s : ℝ) := Real.exp (s*a) * f s
  have h (s : ℝ) (hs : 0 < s) : HasDerivAt F 0 s := by
    convert (((hasDerivAt_id' s).mul_const a).exp.mul (hd s hs)) using 1
    ring
  have he : ∀ᶠ s in 𝓝[>] (0:ℝ), F s = F t := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx => (h x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (h x hx).deriv) hs ht
  have hc : Tendsto F (𝓝[>] 0) (𝓝 b) := by
    have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_mul,Real.exp_zero,one_mul] using (hi.mul_const a).rexp.mul h₀
  have hb : b = F t := tendsto_nhds_unique hc (tendsto_const_nhds.congr' (he.mono fun _ hs => hs.symm))
  dsimp only [F] at hb
  rw [hb,neg_mul,Real.exp_neg,inv_mul_cancel_left₀ (Real.exp_pos _).ne']

theorem solution_unique (h : heatSolution hσ u w) {t : ℝ} (ht : 0 < t) :
    w t = evolution hσ t u := by
  apply by_coords hσ
  intro i
  rw [evolution_coord hσ ht]
  exact integrating_factor (tendsto_const_nhds.inner h.1)
    (fun _ hs => solution_scalar hσ h i hs) ht

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## EvolutionDensity -/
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

/-- Heat diagonal times conformal area, expressed relative to planar
Lebesgue measure. All assertions about pointwise values are a.e. -/
def diagonalTerm (t : ℝ) (i : ℕ) (z : ℂ) :=
  Real.exp (-t * minMax σ i) * (areaMode hσ i z)^2

def diagonal (t : ℝ) (z : ℂ) := ∑' i, diagonalTerm hσ t i z

theorem diagonalTerm_nonneg (t : ℝ) (i : ℕ) (z : ℂ) : 0 ≤ diagonalTerm hσ t i z :=
  mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

theorem diagonal_nonneg (t : ℝ) (z : ℂ) : 0 ≤ diagonal hσ t z :=
  tsum_nonneg fun i => diagonalTerm_nonneg hσ t i z

theorem diagonal_supported (t : ℝ) : ∀ᵐ z ∂volume, z ∉ D → diagonal hσ t z = 0 := by
  have h (i : ℕ) := (disk_support hσ _).mp (area_mem hσ i)
  filter_upwards [eventually_countable_forall.mpr h] with z hz
  intro hd
  simp [diagonal,diagonalTerm,fun i => hz i hd]

theorem unit_integral (i : ℕ) : ∫ z, (areaMode hσ i z)^2 = 1 := by
  have h := real_inner_self_eq_norm_sq (areaMode hσ i)
  rw [(area_orthonormal hσ).norm_eq_one,one_pow,L2.inner_def] at h
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards with z
  rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

theorem term_integrable (t : ℝ) (i : ℕ) : Integrable (diagonalTerm hσ t i) volume :=
  (Lp.memLp (areaMode hσ i)).integrable_sq.const_mul _

theorem term_integral (t : ℝ) (i : ℕ) :
    ∫ z, diagonalTerm hσ t i z = Real.exp (-t * minMax σ i) := by
  simp only [diagonalTerm,integral_const_mul,unit_integral,mul_one]

theorem diagonal_expense {t : ℝ} (ht : 0 < t) :
    Summable (fun i => ∫ z, ‖diagonalTerm hσ t i z‖) := by
  obtain ⟨_,_,h⟩ := geometric_majorant hσ
  simpa only [Real.norm_eq_abs,abs_of_nonneg (diagonalTerm_nonneg hσ t _ _),
    term_integral] using ((h t ht).1 :
      Summable (fun i => Real.exp (-t * minMax σ i)))

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## EvolutionObserve -/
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

theorem diagonal_integral {t : ℝ} (ht : 0 < t) :
    ∫ z, diagonal hσ t z = heat σ t := by
  unfold diagonal
  rw [← integral_tsum_of_summable_integral_norm
    (term_integrable hσ t) (diagonal_expense hσ ht)]
  simp only [term_integral,heat]

theorem diagonal_integrable {t : ℝ} (ht : 0 < t) : Integrable (diagonal hσ t) volume := by
  obtain ⟨_,_,h⟩ := heat_bound hσ
  by_contra hn
  exact (h t ht).1.ne' ((diagonal_integral hσ ht).symm.trans (integral_undef hn))

theorem diagonal_disk {t : ℝ} (ht : 0 < t) : ∫ z in D, diagonal hσ t z = heat σ t := by
  rw [← integral_indicator measurableSet_ball,← diagonal_integral hσ ht]
  apply integral_congr_ae
  filter_upwards [diagonal_supported hσ t] with z hz
  by_cases h : z ∈ D
  · exact indicator_of_mem h _
  · rw [indicator_of_notMem h,hz h]

variable {q : ℂ → ℝ} {M : ℝ}
theorem probe_integrable (hq : Measurable q) (hb : ∀ z, ‖q z‖ ≤ M)
    {f : ℂ → ℝ} (hf : Integrable f volume) :
    Integrable (fun z => q z * f z) volume := by
  apply (hf.norm.const_mul M).mono' (hq.aestronglyMeasurable.mul hf.1)
  exact ae_of_all _ fun z => by rw [Pi.mul_apply,norm_mul]; exact mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)

theorem probe_bound (hq : Measurable q) (hb : ∀ z, ‖q z‖ ≤ M)
    {f : ℂ → ℝ} (hf : Integrable f volume) :
    (∫ z, ‖q z * f z‖) ≤ M * ∫ z, ‖f z‖ := by
  rw [← integral_const_mul]
  apply integral_mono (probe_integrable hq hb hf).norm (hf.norm.const_mul _)
  intro z
  dsimp only
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)

theorem probe_diagonal (hq : Measurable q) (hb : ∀ z, ‖q z‖ ≤ M)
    {t : ℝ} (ht : 0 < t) :
    HasSum (fun i => Real.exp (-t * minMax σ i) * ∫ z, q z * (areaMode hσ i z)^2)
      (∫ z, q z * diagonal hσ t z) := by
  let F (i : ℕ) (z : ℂ) := q z * diagonalTerm hσ t i z
  have hs : Summable (fun i => ∫ z, ‖F i z‖) :=
    Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _)
      (fun i => probe_bound hq hb (term_integrable hσ t i))
      ((diagonal_expense hσ ht).mul_left M)
  simp only [diagonal,← tsum_mul_left]
  apply (hasSum_integral_of_summable_integral_norm
    (fun i => probe_integrable hq hb (term_integrable hσ t i)) hs).congr_fun
  intro i
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun _ => mul_left_comm _ _ _

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## EvolutionLocalized -/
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

def coefficientAt (q : ℂ → ℝ) (i : ℕ) := ∫ z, q z * (areaMode hσ i z)^2

def localHeat (q : ℂ → ℝ) (t : ℝ) := ∫ z, q z * diagonal hσ t z

variable {q : ℂ → ℝ} {M : ℝ}
theorem coefficient_bound (hq : Measurable q) (hb : ∀ z, ‖q z‖ ≤ M) (i : ℕ) :
    ‖coefficientAt hσ q i‖ ≤ M := by
  refine (norm_integral_le_integral_norm _).trans
    ((probe_bound hq hb (Lp.memLp (areaMode hσ i)).integrable_sq).trans_eq ?_)
  simp only [Real.norm_eq_abs,abs_pow,sq_abs,unit_integral,mul_one]

theorem local_bound (hq : Measurable q) (hb : ∀ z, ‖q z‖ ≤ M) {t : ℝ} (ht : 0 < t) :
    ‖localHeat hσ q t‖ ≤ M * heat σ t := by
  refine (norm_integral_le_integral_norm _).trans
    ((probe_bound hq hb (diagonal_integrable hσ ht)).trans_eq ?_)
  simp only [Real.norm_eq_abs,abs_of_nonneg (diagonal_nonneg hσ t _),diagonal_integral hσ ht]

theorem local_derivative (hq : Measurable q) (hb : ∀ z, ‖q z‖ ≤ M)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (localHeat hσ q)
      (∑' i, -minMax σ i * Real.exp (-t * minMax σ i) * coefficientAt hσ q i) t := by
  let g := fun i s => Real.exp (-s * minMax σ i) * coefficientAt hσ q i
  let d := fun i s => -minMax σ i * Real.exp (-s * minMax σ i) * coefficientAt hσ q i
  have hd (i : ℕ) (s : ℝ) : HasDerivAt (g i) (d i s) s := by
    simpa only [g,d,neg_one_mul,mul_comm (Real.exp _)] using
      (((hasDerivAt_id' s).neg.mul_const (minMax σ i)).exp).mul_const (coefficientAt hσ q i)
  have he (i : ℕ) (s : ℝ) (hs : s ∈ Ioi (t/2)) :
      ‖d i s‖ ≤ minMax σ i * Real.exp (-(t/2) * minMax σ i) * M := by
    have hp := minMax_pos hσ i
    dsimp only [d]
    rw [norm_mul,norm_mul,norm_neg,
      Real.norm_eq_abs,abs_of_pos hp,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (le_of_lt hs)) hp.le)) hp.le)
      (coefficient_bound hσ hq hb i) (norm_nonneg _) (by positivity)
  have h := hasDerivAt_tsum_of_isPreconnected (g := g) (g' := d)
    ((heat_derivative hσ (half_pos ht)).2.summable.mul_right M)
    isOpen_Ioi isPreconnected_Ioi (fun i y _ => hd i y) he (half_lt_self ht)
    (probe_diagonal hσ hq hb ht).summable (half_lt_self ht)
  exact h.congr_of_eventuallyEq ((eventually_gt_nhds ht).mono
    fun _ hs => (probe_diagonal hσ hq hb hs).tsum_eq.symm)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## VariationScalar -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

/-- Spectral multiplier as a function of a positive Green eigenvalue. -/
def profile (t x : ℝ) := Real.exp (-t / x)
def slopeAt (t x : ℝ) := profile t x * (t / x^2)
def curvatureAt (t x : ℝ) := profile t x * (t^2 / x^4 - 2*t / x^3)

theorem profile_deriv (t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (profile t) (slopeAt t x) x := by
  convert ((hasDerivAt_const x (-t)).div (hasDerivAt_id' x) hx.ne').exp using 1
  unfold slopeAt profile
  simp only [Pi.div_apply]
  ring

theorem slopeAt_deriv (t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (slopeAt t) (curvatureAt t x) x := by
  convert (profile_deriv t hx).mul ((hasDerivAt_const x t).div ((hasDerivAt_id' x).pow 2) (by simp [hx.ne'])) using 1
  unfold curvatureAt slopeAt
  simp only [Pi.div_apply,Pi.pow_apply]
  field_simp
  ring

theorem profile_control {t x : ℝ} (ht : 0 < t) (hx : 0 < x) (n : ℕ) :
    profile t x * (t / x)^n ≤ n.factorial := by
  rw [profile,neg_div,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  exact (div_le_iff₀ (by positivity : 0 < (n.factorial : ℝ))).mp
    (Real.pow_div_factorial_le_exp (t/x) (by positivity) n)

theorem curvature_bound {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    ‖curvatureAt t x‖ ≤ 36 / t^2 := by
  have h₃ := profile_control ht hx 3
  have h₄ := profile_control ht hx 4
  have hn : 0 ≤ profile t x := (Real.exp_pos _).le
  norm_num [Nat.factorial] at h₃ h₄
  rw [Real.norm_eq_abs,le_div_iff₀ (sq_pos_of_pos ht),← abs_of_pos (sq_pos_of_pos ht),
    ← abs_mul,show curvatureAt t x * t^2 =
      profile t x * (t / x)^4 - 2 * (profile t x * (t / x)^3) by
        unfold curvatureAt
        field_simp]
  exact abs_sub_le_iff.mpr ⟨by linarith [show 0 ≤ profile t x * (t / x)^3 by positivity],
    by linarith [show 0 ≤ profile t x * (t / x)^4 by positivity]⟩

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## VariationTaylor -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

theorem slope_bound {t x y : ℝ} (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    ‖slopeAt t y - slopeAt t x‖ ≤ 36 / t^2 * ‖y-x‖ := by
  apply (convex_Ioi (0:ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun _ hz => (slopeAt_deriv t hz).differentiableAt) _ hx hy
  intro z hz
  rw [(slopeAt_deriv t hz).deriv]
  exact curvature_bound ht hz

theorem profile_taylor {t x y : ℝ} (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    ‖profile t y - profile t x - slopeAt t x * (y-x)‖ ≤ 36 / t^2 * (y-x)^2 := by
  let f (z : ℝ) := profile t z - slopeAt t x * z
  have hd (z : ℝ) (hz : z ∈ uIcc x y) : HasDerivAt f (slopeAt t z - slopeAt t x) z := by
    have hp := lt_of_lt_of_le (lt_min hx hy) hz.1
    simpa only [f,mul_one] using
      (profile_deriv t hp).sub ((hasDerivAt_id' z).const_mul (slopeAt t x))
  have hb (z : ℝ) (hz : z ∈ uIcc x y) :
      ‖deriv f z‖ ≤ 36 / t^2 * ‖y-x‖ := by
    rw [(hd z hz).deriv]
    apply (slope_bound ht hx (lt_of_lt_of_le (lt_min hx hy) hz.1)).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← dist_eq_norm,← dist_eq_norm,dist_comm z,dist_comm y]
    exact Real.dist_left_le_of_mem_uIcc hz
  have he := (convex_uIcc x y).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hd z hz).differentiableAt) hb left_mem_uIcc right_mem_uIcc
  rw [mul_assoc,← sq,Real.norm_eq_abs (y-x),sq_abs] at he
  rw [show profile t y - profile t x - slopeAt t x * (y-x) = f y - f x by unfold f; ring]
  exact he

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## VariationRelative -/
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
variable {τ : ℂ → ℝ} (hτ : ContinuousOn τ (closedBall 0 1))

def contrast (σ τ : ℂ → ℝ) (z : ℂ) := (densityRoot τ z / densityRoot σ z)^2 - 1

include hσ hτ in
theorem contrast_meas : Measurable (contrast σ τ) :=
  (((root_meas hτ).div (root_meas hσ)).pow_const 2).sub_const 1

theorem contrast_value (z : ℂ) (hz : z ∈ closedBall (0:ℂ) 1) :
    contrast σ τ z = Real.exp (2 * (τ z - σ z)) - 1 := by
  rw [contrast,densityRoot,densityRoot,if_pos hz,if_pos hz,← Real.exp_sub,
    two_mul,Real.exp_add,sq]

def mixed (q : ℂ → ℝ) (x y : Plain) := ∫ z, q z * (x z * y z)

theorem mixed_symm (q : ℂ → ℝ) (x y : Plain) : mixed q x y = mixed q y x := by
  unfold mixed
  simp_rw [mul_comm (x _) (y _)]

theorem green_diff (x y : H0) :
    ⟪green hτ x - green hσ x,y⟫_ℝ =
    (2 * Real.pi)⁻¹ * mixed (contrast σ τ) (weighted hσ x) (weighted hσ y) := by
  rw [inner_sub_left,green_pair,green_pair,← mul_sub,L2.inner_def,L2.inner_def,
    ← integral_sub (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  congr 1
  apply integral_congr_ae
  change ∀ᵐ z ∂volume, ⟪multiply hτ (toL2 x) z,multiply hτ (toL2 y) z⟫_ℝ -
    ⟪multiply hσ (toL2 x) z,multiply hσ (toL2 y) z⟫_ℝ =
    contrast σ τ z * (multiply hσ (toL2 x) z * multiply hσ (toL2 y) z)
  filter_upwards [multiply_ae hτ (toL2 x),multiply_ae hτ (toL2 y),
    multiply_ae hσ (toL2 x),multiply_ae hσ (toL2 y)] with z hx hy hx' hy'
  rw [hx,hy,hx',hy',RCLike.inner_apply',RCLike.inner_apply',contrast]
  have hp := root_pos σ z
  simp
  field_simp

theorem mixed_smul (q : ℂ → ℝ) (x y : Plain) (a b : ℝ) :
    mixed q (a • x) (b • y) = (a*b) * mixed q x y := by
  unfold mixed
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul a x,Lp.coeFn_smul b y] with z hx hy
  simp only [hx,hy,Pi.smul_apply,smul_eq_mul]
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## VariationMatrix -/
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
variable {τ : ℂ → ℝ} (hτ : ContinuousOn τ (closedBall 0 1))

def deltaMode (i : ℕ) := green hτ (modeVec hσ i) - green hσ (modeVec hσ i)

def entry (q : ℂ → ℝ) (i j : ℕ) := mixed q (areaMode hσ i) (areaMode hσ j)

theorem weighted_reverse (i : ℕ) : weighted hσ (modeVec hσ i) =
    Real.sqrt (2 * Real.pi * rate hσ i) • areaMode hσ i := by
  have hp := rate_pos hσ i
  rw [areaMode,unitMode,map_smul,smul_inv_smul₀ (by positivity :
    Real.sqrt (2 * Real.pi * rate hσ i) ≠ 0)]

theorem matrix_delta (i j : ℕ) :
    ⟪deltaMode hσ hτ i,modeVec hσ j⟫_ℝ =
      Real.sqrt (rate hσ i) * Real.sqrt (rate hσ j) * entry hσ (contrast σ τ) i j := by
  rw [deltaMode,green_diff,weighted_reverse,weighted_reverse,mixed_smul,entry,
    Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi),
    Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
  have hp : 2 * Real.pi ≠ 0 := by positivity
  rw [mul_mul_mul_comm (Real.sqrt (2 * Real.pi)) _ (Real.sqrt (2 * Real.pi)),
    ← sq,Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi),mul_assoc (2 * Real.pi),
    inv_mul_cancel_left₀ hp]

theorem matrix_diagonal (i : ℕ) :
    ⟪deltaMode hσ hτ i,modeVec hσ i⟫_ℝ =
      rate hσ i * coefficientAt hσ (contrast σ τ) i := by
  rw [matrix_delta,← sq,Real.sq_sqrt (rate_pos hσ i).le]
  simp only [entry,mixed,coefficientAt,sq]

theorem matrix_square (i j : ℕ) :
    ⟪deltaMode hσ hτ i,modeVec hσ j⟫_ℝ^2 ≤
      (rate hσ i)^2 * entry hσ (contrast σ τ) i j ^ 2 +
      (rate hσ j)^2 * entry hσ (contrast σ τ) j i ^ 2 := by
  have he : entry hσ (contrast σ τ) j i = entry hσ (contrast σ τ) i j := mixed_symm _ _ _
  rw [matrix_delta,mul_pow,mul_pow,Real.sq_sqrt (rate_pos hσ i).le,
    Real.sq_sqrt (rate_pos hσ j).le,he,← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (rate hσ i - rate hσ j)])
    (sq_nonneg _)

end DiskDet.Sobolev.DirichletHeat

end
end
