import DiskDet.SemicircleFirstChaos

/-! # A Sobolev probe jointly with a first-chaos observation
Covariance is recorded by a vector of the actual negative Sobolev space. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped InnerProductSpace NNReal
noncomputable section
namespace DiskDet.Semicircle
open HarmonicMass Sobolev
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "H" => Lp ℝ 2 Pstd
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw;infer_instance

variable (v : ℕ → H0) (hv : Summable (fun i => ‖v i‖^2))
  (L : H0 →L[ℝ] ℝ) (Z : H)

def seriesVector : Lp H0 2 Pstd := ∑' j, Series.mode (GaussianSeries.coord j) (v j)

def probeVector : H := L.compLpL 2 Pstd (seriesVector v)

def covector : H0 := ∫ x, Z x • seriesVector v x ∂Pstd

theorem covector_proj : L (covector v Z) = ⟪probeVector v L,Z⟫_ℝ := by
  have hi : Integrable (fun x => Z x • seriesVector v x) Pstd := by
    refine Integrable.mono' ((Lp.memLp Z).norm.integrable_mul (Lp.memLp (seriesVector v)).norm)
      ((Lp.aestronglyMeasurable Z).smul (Lp.aestronglyMeasurable _)) ?_
    exact ae_of_all _ fun _ => (norm_smul _ _).le
  rw [covector,← L.integral_comp_comm hi,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [L.coeFn_compLpL (seriesVector v)] with x hx
  rw [probeVector,hx,map_smul]
  simp [RCLike.inner_apply]

include hv in
theorem probe_first : probeVector v L ∈ firstChaos := by
  have hs := (GaussianSeries.gaussian_mode_summable v hv).hasSum.mapL (L.compLpL 2 Pstd)
  refine (Submodule.isClosed_topologicalClosure coordSpan).mem_of_tendsto hs
    (Eventually.of_forall ?_)
  intro s
  apply Submodule.sum_mem
  intro j _
  have he : L.compLpL 2 Pstd (Series.mode (GaussianSeries.coord j) (v j)) =
      L (v j) • GaussianSeries.coord j := by
    apply Lp.ext
    filter_upwards [L.coeFn_compLpL (Series.mode (GaussianSeries.coord j) (v j)),
      (ContinuousLinearMap.toSpanSingleton ℝ (v j)).coeFn_compLp (GaussianSeries.coord j),
      Lp.coeFn_smul (L (v j)) (GaussianSeries.coord j)] with x h k h'
    rw [h,h',Series.mode,k]
    simp [mul_comm]
  rw [he]
  exact firstChaos.smul_mem _ (coordSpan.le_topologicalClosure
      (Submodule.subset_span (mem_range_self j)))

include hv in
theorem probe_ae : ⇑(probeVector v L) =ᵐ[Pstd] fun x => L (Readout.field id v x) := by
  filter_upwards [L.coeFn_compLpL (seriesVector v),Quenched.gaussian_partial_ae v hv]
    with x h hx
  exact h.trans (congrArg L hx.limUnder_eq.symm)

include hv in
theorem probe_combo (t s : ℝ) :
    ⇑(t • probeVector v L + (-s) • Z) =ᵐ[Pstd]
      fun x => t * L (Readout.field id v x) - s * Z x := by
  filter_upwards [probe_ae v hv L,Lp.coeFn_add (t • probeVector v L) ((-s) • Z),
    Lp.coeFn_smul t (probeVector v L),Lp.coeFn_smul (-s) Z] with x h h₁ h₂ h₃
  rw [h₁,Pi.add_apply,h₂,h₃,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,h]
  ring

theorem probe_norm (t s : ℝ) :
    ‖t • probeVector v L + (-s) • Z‖^2 =
      t^2 * ‖probeVector v L‖^2 + s^2 * ‖Z‖^2 - 2*t*s*L (covector v Z) := by
  rw [covector_proj,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  ring


end DiskDet.Semicircle
end
