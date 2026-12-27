import DiskDet.ChartDualTransport
import DiskDet.DiskMultiplier

/-! The local strong dual topology equals convergence after all smooth compact cutoffs. -/
open MeasureTheory Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace
noncomputable section
namespace DiskDet.Sobolev
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 150000

namespace Cutoff

def multiplier (χ : Test) : Multiplier := ⟨χ.val,fun _ _ => (smooth χ).contDiffAt⟩

def cut (χ : Test) : LocalDual →L[ℝ] H0 :=
  (multiplier χ).op.adjoint.comp ((ContinuousLinearMap.proj (local_test_support χ).choose).comp
    coherent.subtypeL)

theorem pairing (χ : Test) (u : LocalDual) (f : Test) :
    ⟪into f,cut χ u⟫_ℝ = localRead ((multiplier χ).weight f) u := by
  let n := (local_test_support χ).choose
  have hs : tsupport ((multiplier χ).weight f).val ⊆ ball 0 (localRadius n) :=
    tsupport_mul_subset_left.trans (local_test_support χ).choose_spec
  change ⟪into f,(multiplier χ).op.adjoint (u.val n)⟫_ℝ = _
  rw [ContinuousLinearMap.adjoint_inner_right,Multiplier.op_into,localRead_eq _ _ hs]

theorem exists_cut (n : ℕ) :
    ∃ χ : Test, ∀ z ∈ ball (0:ℂ) (localRadius n), χ.val z = 1 := by
  let χ : ContDiffBump (0 : ℂ) := ⟨localRadius n,localRadius (n+1),
    localRadius_pos n,localRadius_mono (Nat.lt_succ_self n)⟩
  have hs : tsupport (χ : ℂ → ℝ) ⊆ D := by
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball (localRadius_lt_one (n+1))
  exact ⟨⟨χ,χ.contDiff,hs⟩,fun _ hz => (χ.eventuallyEq_one_of_mem_ball hz).eq_of_nhds⟩

theorem recover (n : ℕ) (χ : Test) (hχ : ∀ z ∈ ball (0:ℂ) (localRadius n), χ.val z = 1)
    (u : LocalDual) : (localStage n).starProjection (cut χ u) = u.val n := by
  apply TripleAction.stage_ext (Submodule.starProjection_apply_mem _ _) (localDual_mem u n)
  intro f hf
  have hw : (multiplier χ).weight f = f := by
    apply Subtype.ext
    funext z
    change χ.val z * f.val z = _
    by_cases hz : z ∈ tsupport f.val
    · rw [hχ z (hf hz),one_mul]
    rw [image_eq_zero_of_notMem_tsupport hz,mul_zero]
  refine (Submodule.inner_orthogonalProjection_eq_of_mem_left
    (⟨into f,into_localStage f hf⟩ : localStage n) (cut χ u)).trans ?_
  exact (pairing χ u f).trans (by rw [hw,localRead_eq _ _ hf])

theorem tendsto_iff {ι : Type*} {l : Filter ι} {F : ι → LocalDual} {v : LocalDual} :
    Tendsto F l (𝓝 v) ↔ ∀ χ : Test, Tendsto (fun i => cut χ (F i)) l (𝓝 (cut χ v)) := by
  refine ⟨fun h χ => ((cut χ).continuous.tendsto _).comp h,fun h => ?_⟩
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro n
  obtain ⟨χ,hχ⟩ := exists_cut n
  have he := ((localStage n).starProjection.continuous.tendsto _).comp (h χ)
  simpa only [Function.comp_def,recover n χ hχ] using he

end Cutoff
end DiskDet.Sobolev
