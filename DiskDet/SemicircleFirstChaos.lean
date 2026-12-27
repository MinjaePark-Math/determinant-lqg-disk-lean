import DiskDet.SemicircleFull
import DiskDet.HalfPlane

/-! # First Gaussian chaos for the full sequence
The pinning functional and Sobolev observations must be jointly Gaussian.
We use the closed span of all coordinate variables, so that a harmonic
semicircle and an arbitrary continuous linear observation use the same noise. -/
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

def coordSpan := Submodule.span ℝ (range GaussianSeries.coord)
def firstChaos := coordSpan.topologicalClosure

theorem scalar_mode (X : H) (b : ℝ) : Series.mode X b = b • X := by
  apply Lp.ext
  filter_upwards [(ContinuousLinearMap.toSpanSingleton ℝ b).coeFn_compLp X,
    Lp.coeFn_smul b X] with ω h k
  rw [Series.mode,h,k]
  exact mul_comm _ _

theorem finite_coord_gaussian {X : H} (h : X ∈ coordSpan) :
    (Pstd).map X = gaussianReal 0 (‖X‖^2).toNNReal := by
  obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  have hc (i) (hi : i ∉ c.support) : c i = 0 := Finsupp.notMem_support_iff.mp hi
  have hs : Summable (fun i => ‖c i‖ ^ 2) :=
    summable_of_ne_finset_zero (s := c.support) (fun i hi => by simp [hc i hi])
  let T := ∑' i, Series.mode (GaussianSeries.coord i) (c i)
  have he : ⇑T =ᵐ[Pstd] Readout.field id c := by
    filter_upwards [Quenched.gaussian_partial_ae (⇑c) hs] with ω hω
    exact hω.limUnder_eq.symm
  have ht : T = ∑ i ∈ c.support, c i • GaussianSeries.coord i := by
    unfold T
    simp_rw [scalar_mode]
    exact tsum_eq_sum (fun i hi => by rw [hc i hi,zero_smul])
  have hv : ‖T‖^2 = ∑' i, c i ^ 2 := by
    rw [ht,tsum_eq_sum (s := c.support) (fun i hi => by simp [hc i hi]),
      ← real_inner_self_eq_norm_sq]
    simpa only [sq] using GaussianSeries.coord_orthonormal.inner_sum (⇑c) (⇑c) c.support
  have hg := FullField.projected_standard (⇑c) hs (ContinuousLinearMap.id ℝ ℝ)
  change ((Pstd).map (Readout.field id c)).map id =
    gaussianReal 0 ⟨∑' i, c i ^ 2,_⟩ at hg
  rw [Measure.map_id] at hg
  simp only [Finsupp.sum]
  rw [← ht,Measure.map_congr he,hg]
  congr 1
  exact NNReal.eq (hv.symm.trans (Real.coe_toNNReal _ (sq_nonneg _)).symm)

theorem first_gaussian {X : H} (h : X ∈ firstChaos) :
    (Pstd).map X = gaussianReal 0 (‖X‖^2).toNNReal := by
  change X ∈ (coordSpan.topologicalClosure : Set H) at h
  rw [Submodule.topologicalClosure_coe] at h
  obtain ⟨Y,hY,hl⟩ := mem_closure_iff_seq_limit.mp h
  obtain ⟨k,hk,he⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  apply Measure.ext_of_charFun
  funext t
  let T := BoundedContinuousFunction.innerProbChar t
  have lim : Tendsto (fun n => charFun ((Pstd).map (Y (k n))) t)
      atTop (𝓝 (charFun ((Pstd).map X) t)) := by
    have e (Z : H) : charFun ((Pstd).map Z) t = ∫ ω, T (Z ω) ∂Pstd := by
      rw [charFun_eq_integral_innerProbChar, integral_map (Lp.memLp Z).aemeasurable
        T.continuous.aestronglyMeasurable]
    simp_rw [e]
    apply tendsto_integral_filter_of_norm_le_const
    · exact Eventually.of_forall fun n =>
        T.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
    · exact ⟨‖T‖,Eventually.of_forall fun n => ae_of_all _ fun ω => T.norm_coe_le_norm _⟩
    · filter_upwards [he] with ω hω
      exact T.continuous.continuousAt.tendsto.comp hω
  refine tendsto_nhds_unique lim ?_
  simp_rw [fun n => finite_coord_gaussian (hY (k n)),charFun_gaussianReal,
    Real.coe_toNNReal _ (sq_nonneg _)]
  have hc : Continuous (fun a : ℝ => Complex.exp ((t:ℂ) * (↑(0:ℝ)) * Complex.I -
      (a:ℂ) * (t:ℂ)^2 / 2)) := by fun_prop
  exact hc.continuousAt.tendsto.comp ((hl.comp hk.tendsto_atTop).norm.pow 2)

theorem series_first (v : ℕ → ℝ) :
    (∑' j, Series.mode (GaussianSeries.coord j) (v j)) ∈ firstChaos := by
  by_cases h : Summable (fun j => Series.mode (GaussianSeries.coord j) (v j))
  · apply (Submodule.isClosed_topologicalClosure coordSpan).mem_of_tendsto h.hasSum
    refine Eventually.of_forall fun s => ?_
    apply Submodule.sum_mem
    intro j _
    rw [scalar_mode]
    exact firstChaos.smul_mem _ (coordSpan.le_topologicalClosure
      (Submodule.subset_span (mem_range_self j)))
  · rw [tsum_eq_zero_of_not_summable h]
    exact firstChaos.zero_mem

theorem gaussianSpace_first : gaussianSpace ≤ firstChaos := by
  apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure coordSpan)
  apply Submodule.span_le.mpr
  rintro _ ⟨z,rfl⟩
  exact series_first (fun j => mode j z.val)


end DiskDet.Semicircle
end
