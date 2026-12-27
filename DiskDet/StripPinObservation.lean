import DiskDet.StripFreeLength

/-! Joint pinning of the entire disk field and an additional semicircle observation. -/
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped InnerProductSpace NNReal ENNReal
noncomputable section
namespace DiskDet.DiameterGreen
open Semicircle HarmonicMass Sobolev
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "H" => Lp ℝ 2 Pstd
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
variable (A : SmoothBasis) {r : ℝ}

def observeArc (x r : ℝ) (ω : FreeSample) := (diskSample A ω, fullMean A x r ω)

def pinCov (x r : ℝ) := covariance (fullMean A x r) (fullMean A 0 1) freeSource

theorem observe_meas (x r : ℝ) : Measurable (observeArc A x r) :=
  (sum_centeredLaw A).measurable.prodMk (full_meas A x r)

theorem scalar_split (L : H0 × ℝ →L[ℝ] ℝ) (x : H0) (s : ℝ) :
    L (x,s) = L (x,0) + s * L (0,1) := by
  rw [← smul_eq_mul,← map_smul,← map_add]
  simp

theorem mixed_read (v : ℕ → H0) (hv : Summable (fun i => ‖v i‖^2))
    (L : H0 →L[ℝ] ℝ) (X Z : H) (b t s : ℝ) :
    ⇑(t • (probeVector v L + b • X) + (-s) • Z) =ᵐ[Pstd]
      fun x => t * (L (Readout.field id v x) + b * X x) - s * Z x := by
  let T := probeVector v L + b • X
  filter_upwards [probe_ae v hv L,Lp.coeFn_add (t • T) ((-s) • Z),
    Lp.coeFn_smul t T,Lp.coeFn_smul (-s) Z,Lp.coeFn_add (probeVector v L) (b • X),
    Lp.coeFn_smul b X] with x h h₁ h₂ h₃ h₄ h₅
  change (t • T + (-s) • Z) x = _
  rw [h₁,Pi.add_apply,h₂,h₃,Pi.smul_apply,Pi.smul_apply]
  unfold T
  rw [h₄,Pi.add_apply,h,h₅,Pi.smul_apply]
  simp only [smul_eq_mul]
  ring

theorem mixed_norm (X Z : H) (t s : ℝ) :
    ‖t • X + (-s) • Z‖^2 = t^2 * ‖X‖^2 + s^2 * ‖Z‖^2 - 2*t*s*⟪X,Z⟫_ℝ := by
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
    mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  ring

theorem pin_observation (x : ℝ) (hr : 0 < r) :
    HalfPlane.GaussianPair freeSource (observeArc A x r) (fun ω => -fullMean A 0 1 ω)
      (unitCorrection,pinCov A x r) (fullVariance 0 one_pos) := by
  intro L
  let l := L.comp (ContinuousLinearMap.inl ℝ H0 ℝ)
  let b := L (0,1)
  let S := probeVector (bulk A.e) l + b • bulkVector A x r
  let T := probeVector harmonicImage l + b • meanVector x r
  let U := bulkVector A 0 1
  let V := meanVector 0 1
  have hS : S ∈ firstChaos := firstChaos.add_mem (probe_first _ (bulk_summable A.e A.ortho) _)
    (firstChaos.smul_mem b (series_first _))
  have hT : T ∈ firstChaos := firstChaos.add_mem (probe_first _ harmonic_summable _)
    (firstChaos.smul_mem b (gaussianSpace_first (mean_mem x hr)))
  have he : ⟪S,U⟫_ℝ + ⟪T,V⟫_ℝ = L (unitCorrection,pinCov A x r) := by
    rw [scalar_split]
    have hbase : unitCorrection = rebase A 0 1 := (rebase_eq A 0 one_pos).symm
    rw [hbase]
    change _ = l (rebase A 0 1) + pinCov A x r * b
    unfold S T U V
    rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      pinCov,full_covariance A x hr 0 one_pos,bulk_inner A x hr 0 one_pos,
      rebase,map_add,covector_proj,covector_proj]
    ring
  refine ⟨‖S‖^2 + ‖T‖^2,fun t s => ?_⟩
  let F := t • S + (-s) • U
  let G := t • T + (-s) • V
  have h₁ : F ∈ firstChaos := firstChaos.add_mem
    (firstChaos.smul_mem t hS) (firstChaos.smul_mem (-s) (series_first _))
  have h₂ : G ∈ firstChaos := firstChaos.add_mem
    (firstChaos.smul_mem t hT) (firstChaos.smul_mem (-s) (gaussianSpace_first (mean_mem 0 one_pos)))
  refine ⟨(‖F‖^2).toNNReal + (‖G‖^2).toNNReal,?_,?_⟩
  · refine Eq.trans ?_ (coupled_gaussian (first_gaussian h₁) (first_gaussian h₂))
    apply Measure.map_congr
    have hp : MeasurePreserving (@Prod.fst (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd := measurePreserving_fst
    have hq : MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd := measurePreserving_snd
    filter_upwards [hp.quasiMeasurePreserving.ae (mixed_read _ (bulk_summable A.e A.ortho)
      l (bulkVector A x r) U b t s),hq.quasiMeasurePreserving.ae
      (mixed_read _ harmonic_summable l (meanVector x r) V b t s),
      hq.quasiMeasurePreserving.ae harmonicDistribution_ae] with ω h k e
    change F ω.1 = _ at h
    change G ω.2 = _ at k
    rw [observeArc,scalar_split]
    change t * (l (freeBulk A ω + freeHarmonic ω) +
      (bulkVector A x r ω.1 + meanVector x r ω.2) * b) + s * -(U ω.1 + V ω.2) =
      F ω.1 + G ω.2
    rw [h,k,freeHarmonic,e,freeBulk,map_add]
    ring
  · have hU : ‖U‖^2 = ‖traceVector 0 one_pos‖^2 := by
      rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
      exact bulk_inner A 0 one_pos 0 one_pos
    rw [NNReal.coe_add,Real.coe_toNNReal _ (sq_nonneg _),Real.coe_toNNReal _ (sq_nonneg _)]
    unfold F G
    rw [mixed_norm,mixed_norm,hU,fullVariance,← he]
    unfold V
    ring

end DiskDet.DiameterGreen
