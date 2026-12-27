import DiskDet.DirichletEnergy
import DiskDet.DomainComparison
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic

open MeasureTheory Complex Set Metric Filter
open scoped ContDiff RealInnerProductSpace ENNReal NNReal
open InnerProductSpace
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000
namespace DiskDet.Sobolev
noncomputable section

/-! # The Dirichlet completion of the open unit disk

Smooth compact tests are embedded by their gradients divided by √(2π).
Closing this linear range in the real Hilbert space of complex-valued L²
functions realizes the energy completion. The Sobolev inequality on bounded
sets gives a continuous map back to ordinary L², used to pair observations
with tests. -/

abbrev D : Set ℂ := ball 0 1

def tests : Submodule ℝ (ℂ → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ tsupport f ⊆ D}
  zero_mem' := ⟨contDiff_const, by change tsupport (fun _ : ℂ => (0 : ℝ)) ⊆ D; simp [tsupport]⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨hf.1.add hg.1, tsupport_add.trans (union_subset hf.2 hg.2)⟩
  smul_mem' := by
    intro a f hf
    exact ⟨contDiff_const.smul hf.1, (tsupport_smul_subset_right (fun _ => a) f).trans hf.2⟩

abbrev Test := ↥tests
abbrev Grad := Lp ℂ 2 (volume : Measure ℂ)
abbrev Plain := Lp ℝ 2 (volume : Measure ℂ)

theorem smooth (f : Test) : ContDiff ℝ ∞ f.val := f.property.1
theorem inside (f : Test) : tsupport f.val ⊆ D := f.property.2
theorem compact (f : Test) : HasCompactSupport f.val :=
  (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (isClosed_tsupport _)
    ((inside f).trans ball_subset_closedBall)

def values : Test →ₗ[ℝ] Plain where
  toFun f := ((smooth f).continuous.memLp_of_hasCompactSupport (compact f)).toLp f.val
  map_add' _ _ := MemLp.toLp_add _ _
  map_smul' _ _ := MemLp.toLp_const_smul _ _

theorem grad_mem (f : Test) : MemLp (gradient f.val) 2 volume := by
  have hc := (smooth f).continuous_fderiv (by simp)
  have h : Continuous (gradient f.val) := (toDual ℝ ℂ).symm.continuous.comp hc
  apply h.memLp_of_hasCompactSupport
  refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (isClosed_tsupport _) ?_
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  by_contra ho
  exact hz (by
    unfold gradient
    rw [fderiv_of_notMem_tsupport ℝ (fun hs => ho (ball_subset_closedBall (inside f hs))), map_zero])

def gradients : Test →ₗ[ℝ] Grad where
  toFun f := (grad_mem f).toLp _
  map_add' f g := by
    have h : gradient (f.val + g.val) = gradient f.val + gradient g.val := by
      funext x
      simp only [gradient, Pi.add_apply, fderiv_add ((smooth f).differentiable (by simp) x)
        ((smooth g).differentiable (by simp) x), map_add]
    exact (MemLp.toLp_congr _ _ (Eventually.of_forall fun x => congrFun h x)).trans
      ((grad_mem f).toLp_add (grad_mem g))
  map_smul' a f := by
    have h : gradient (a • f.val) = a • gradient f.val := by
      funext x
      simp only [gradient, Pi.smul_apply, fderiv_const_smul ((smooth f).differentiable (by simp) x),
        map_smulₛₗ, starRingEnd_apply, star_trivial]
    exact (MemLp.toLp_congr _ _ (Eventually.of_forall fun x => congrFun h x)).trans
      (MemLp.toLp_const_smul a (grad_mem f))

def factor : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
theorem factor_pos : 0 < factor := by unfold factor; positivity

def normalized : Test →ₗ[ℝ] Grad := factor • gradients

def pc : ℝ := (eLpNormLESNormFDerivOfLeConst ℝ (volume : Measure ℂ) D 1 2 : ℝ) *
  (volume D ^ ((1:ℝ) - 1 / 2)).toReal

theorem poincare (f : Test) : ‖values f‖ ≤ pc * ‖gradients f‖ := by
  let C := eLpNormLESNormFDerivOfLeConst ℝ (volume : Measure ℂ) D 1 2
  have h₁ : eLpNorm f.val 2 volume ≤ ↑C * eLpNorm (fderiv ℝ f.val) 1 volume := by
    simpa [C] using eLpNorm_le_eLpNorm_fderiv_of_le (volume : Measure ℂ)
      ((smooth f).of_le (by simp)) ((subset_tsupport f.val).trans (inside f))
      (p := 1) (q := 2) le_rfl (by norm_num [Complex.finrank_real_complex])
      (by norm_num [Complex.finrank_real_complex]) isBounded_ball
  have h₂ : eLpNorm (fderiv ℝ f.val) 1 volume ≤ eLpNorm (gradient f.val) 2 volume *
      (volume D ^ ((1:ℝ) - 1/2)) := by
    have hsub : Function.support (fderiv ℝ f.val) ⊆ D :=
      fun x hx => inside f (by by_contra hn; exact hx (fderiv_of_notMem_tsupport ℝ hn))
    have he : eLpNorm (gradient f.val) 2 volume = eLpNorm (fderiv ℝ f.val) 2 volume :=
      eLpNorm_congr_norm_ae (Eventually.of_forall fun _ => (toDual ℝ ℂ).symm.norm_map _)
    rw [he, ← eLpNorm_restrict_eq_of_support_subset (f := fderiv ℝ f.val) (μ := volume) (p := 1) hsub,
      ← eLpNorm_restrict_eq_of_support_subset (f := fderiv ℝ f.val) (μ := volume) (p := 2) hsub]
    simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict D)
      (show (1:ℝ≥0∞) ≤ 2 by norm_num) ((smooth f).continuous_fderiv (by simp)).aestronglyMeasurable
  have hf : volume D ≠ ⊤ := isBounded_ball.measure_lt_top.ne
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (zero_le (C : ℝ≥0∞)))
  have h₄ := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.mul_ne_top (grad_mem f).2.ne
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hf))) h₃
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal] at h₄
  change ‖((smooth f).continuous.memLp_of_hasCompactSupport (μ := volume)
    (p := 2) (compact f)).toLp f.val‖ ≤ pc * ‖(grad_mem f).toLp _‖
  rw [Lp.norm_toLp, Lp.norm_toLp, pc]
  unfold C at h₄
  exact h₄.trans_eq (by ring)

abbrev G₀ := LinearMap.range normalized
abbrev H0 := ↥(G₀.topologicalClosure)

instance complete_H0 : CompleteSpace H0 :=
  G₀.isClosed_topologicalClosure.completeSpace_coe

instance second_H0 : SecondCountableTopology H0 := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  letI : SecondCountableTopology Grad := Lp.SecondCountableTopology
  exact TopologicalSpace.Subtype.secondCountableTopology (G₀.topologicalClosure : Set Grad)

def inc : G₀ →L[ℝ] H0 :=
  (Submodule.inclusion G₀.le_topologicalClosure).mkContinuous 1 (by
    intro x; rw [one_mul]; exact le_rfl)

theorem dense_inc : DenseRange inc := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp (show x.val ∈ closure (G₀ : Set Grad) from
    x.property) ε hε
  exact ⟨inc ⟨y,hy⟩, ⟨⟨y,hy⟩,rfl⟩,hd⟩

theorem iso_inc : Isometry inc := Isometry.of_dist_eq (fun _ _ => rfl)

def into : Test →ₗ[ℝ] H0 := inc.toLinearMap.comp normalized.rangeRestrict

private theorem section_exists : ∃ r : G₀ →ₗ[ℝ] Test, normalized.rangeRestrict.comp r = LinearMap.id :=
  LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.mpr
    (by rintro ⟨x, y, rfl⟩; exact ⟨y,rfl⟩))

private def rep := section_exists.choose

private theorem rep_grad (x : G₀) : normalized (rep x) = x.val :=
  congrArg Subtype.val (LinearMap.congr_fun section_exists.choose_spec x)

theorem value_bound (f : Test) : ‖values f‖ ≤ (pc / factor) * ‖normalized f‖ := by
  change ‖values f‖ ≤ _ * ‖factor • gradients f‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos factor_pos, ← mul_assoc, div_mul_cancel₀ _ factor_pos.ne']
  exact poincare f

def valueOnRange : G₀ →L[ℝ] Plain :=
  (values.comp rep).mkContinuous (pc / factor) (fun x => by
    simpa only [LinearMap.comp_apply, rep_grad, Submodule.coe_norm] using value_bound (rep x))

/-- Continuous extension of the inclusion of compact tests into L². -/
def toL2 : H0 →L[ℝ] Plain :=
  valueOnRange.extend inc dense_inc iso_inc.isUniformInducing

theorem toL2_into (f : Test) : toL2 (into f) = values f := by
  change toL2 (inc (normalized.rangeRestrict f)) = _
  rw [toL2, ContinuousLinearMap.extend_eq]
  change values (rep (normalized.rangeRestrict f)) = values f
  rw [← sub_eq_zero, ← map_sub]
  apply norm_le_zero_iff.mp
  apply (value_bound _).trans
  rw [map_sub, rep_grad]
  simp

/-- The real Dirichlet pairing of compact smooth disk tests. -/
theorem energy (f g : Test) :
    ⟪into f, into g⟫_ℝ = (2 * Real.pi)⁻¹ *
      ∫ z in D, fderiv ℝ f.val z 1 * fderiv ℝ g.val z 1 +
        fderiv ℝ f.val z I * fderiv ℝ g.val z I := by
  have he : ⟪gradients f, gradients g⟫_ℝ =
      ∫ z in D, fderiv ℝ f.val z 1 * fderiv ℝ g.val z 1 +
        fderiv ℝ f.val z I * fderiv ℝ g.val z I := by
    rw [L2.inner_def, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · apply integral_congr_ae
      filter_upwards [(grad_mem f).coeFn_toLp, (grad_mem g).coeFn_toLp] with z hf hg
      change ⟪(grad_mem f).toLp _ z, (grad_mem g).toLp _ z⟫_ℝ = _
      rw [hf,hg]
      have hi (p : Test) (v : ℂ) : fderiv ℝ p.val z v = ⟪gradient p.val z,v⟫_ℝ :=
        (InnerProductSpace.toDual_symm_apply).symm
      rw [hi f 1,hi g 1,hi f I,hi g I]
      simp [Complex.mul_re, mul_comm]
    · intro z hz
      simp [fderiv_of_notMem_tsupport ℝ (fun h => hz (inside f h))]
  change ⟪factor • gradients f, factor • gradients g⟫_ℝ = _
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq, factor, inv_pow,
    Real.sq_sqrt (by positivity), he]

/-- The dual H⁻¹ is represented isometrically by H₀¹ using Riesz.
Ordinary L² observations act by integration against the test. -/
def observe : Plain →L[ℝ] H0 := toL2.adjoint

theorem pairing (u : Plain) (f : Test) : ⟪observe u, into f⟫_ℝ = ⟪u,values f⟫_ℝ := by
  rw [observe, ContinuousLinearMap.adjoint_inner_left, toL2_into]

theorem dense_into : DenseRange into := by
  intro x
  apply closure_mono _ (dense_inc x)
  rintro _ ⟨⟨_,f,rfl⟩,rfl⟩
  exact ⟨f,rfl⟩

theorem values_ae (f : Test) : (values f : ℂ → ℝ) =ᵐ[volume] f.val :=
  ((smooth f).continuous.memLp_of_hasCompactSupport (compact f)).coeFn_toLp

def includeDual : H0 →L[ℝ] StrongDual ℝ H0 :=
  (innerSL ℝ).comp (observe.comp toL2)

theorem includeDual_apply (u v : H0) :
    includeDual u v = ⟪toL2 u, toL2 v⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_left toL2 _ _

theorem into_injective : Function.Injective into := by
  intro f g h
  have he : values f = values g := by rw [← toL2_into, ← toL2_into, h]
  apply Subtype.ext
  have hv := values_ae f
  rw [he] at hv
  exact Measure.eq_of_ae_eq (hv.symm.trans (values_ae g)) (smooth f).continuous (smooth g).continuous

end
end DiskDet.Sobolev
