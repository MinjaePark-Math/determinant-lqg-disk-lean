import DiskDet.StripDriftMaximum

/-! Cameron–Martin translation for a finite family of first-chaos variables. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace DiskDet.DiameterGreen
open Sobolev Semicircle
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
local notation "Ω" => FreeSample
local notation "Pstd" => Loops.coordinateLaw 1
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
variable {ι : Type*} {X : ι → Ω → ℝ} {Y : Ω → ℝ}

theorem LinearNoise.mem {Z : Ω → ℝ} (h : LinearNoise Z) : MemLp Z 2 freeSource := by
  obtain ⟨U,V,_,_,e⟩ := h
  have hp : MeasurePreserving (@Prod.fst (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd := measurePreserving_fst
  have hq : MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd := measurePreserving_snd
  exact (((Lp.memLp U).comp_measurePreserving hp).add
    ((Lp.memLp V).comp_measurePreserving hq)).ae_eq e.symm

theorem linear_projection [Fintype ι] (L : (ι → ℝ) →L[ℝ] ℝ) (x : ι → ℝ) :
    L x = ∑ i, L (Pi.basisFun ℝ ι i) * x i := by
  have h := congrArg L ((Pi.basisFun ℝ ι).sum_repr x)
  simp only [map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul] at h
  exact h.symm.trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)

theorem family_pair [Fintype ι] (hx : ∀ i, LinearNoise (X i)) (hy : LinearNoise Y) :
    HalfPlane.GaussianPair freeSource (fun ω i => X i ω) Y
      (fun i => -covariance (X i) Y freeSource) (variance Y freeSource) := by
  intro L
  let c := fun i => L (Pi.basisFun ℝ ι i)
  let Z := ∑ i, c i • X i
  have hz : LinearNoise Z := LinearNoise.sum _ _ fun i => (hx i).smul (c i)
  have hcov : L (fun i => -covariance (X i) Y freeSource) = -covariance Z Y freeSource := by
    rw [linear_projection,covariance_sum_left (fun i => (hx i).mem.const_smul (c i)) hy.mem]
    simp only [covariance_smul_left,mul_neg,Finset.sum_neg_distrib,c]
  refine ⟨variance Z freeSource,fun t s => ?_⟩
  have he : (fun ω => t * L (fun i => X i ω) + s * Y ω) = t • Z + s • Y := by
    funext ω
    rw [linear_projection]
    simp only [Z,c,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  refine ⟨(variance (t • Z + s • Y) freeSource).toNNReal,?_,?_⟩
  · exact (congrArg (fun f => freeSource.map f) he).trans ((hz.smul t).add (hy.smul s)).gaussian
  · rw [Real.coe_toNNReal _ (variance_nonneg _ _),variance_add (hz.mem.const_smul t)
        (hy.mem.const_smul s),variance_smul,variance_smul,covariance_smul_left,
        covariance_smul_right,hcov]
    ring

end DiskDet.DiameterGreen
