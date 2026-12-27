import DiskDet.SemicircleFunctional
import DiskDet.SemicircleHarmonic
import DiskDet.Quenched

/-! # Semicircle averages of the zero-boundary Gaussian field

The first coordinate of freeSource is the sequence used in freeBulk.
For each arc we average its smooth finite sums and take the limit
on that very sequence. No new Gaussian process is introduced. -/
open MeasureTheory Real Filter Topology Set ProbabilityTheory
open scoped InnerProductSpace NNReal
noncomputable section
namespace DiskDet.Semicircle
open Sobolev
local notation "Pstd" => Loops.coordinateLaw 1
local notation "H" => Lp ℝ 2 Pstd
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw;infer_instance
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 100000

variable (B : SmoothBasis) (x : ℝ) {r : ℝ} (hr : 0 < r)

def bulkVector (B : SmoothBasis) (x r : ℝ) : H :=
  ∑' j, Series.mode (GaussianSeries.coord j) (traceValue x r (B.e j))

def bulkMean (B : SmoothBasis) (x r : ℝ) (ω : FreeSample) := bulkVector B x r ω.1

def bulkTest (B : SmoothBasis) (ω : FreeSample) (n : ℕ) : Test :=
  ∑ j ∈ Finset.range n, ω.1 j • B.e j

theorem bulkTest_field (ω : FreeSample) (n : ℕ) :
    observe (values (bulkTest B ω n)) = Readout.partialSum (bulk B.e) n ω.1 := by
  simp only [bulkTest,map_sum,map_smul,Readout.partialSum,bulk]

include hr

theorem bulk_series :
    ∀ᵐ ω ∂Pstd, Tendsto (fun n => ∑ j ∈ Finset.range n, ω j • traceValue x r (B.e j))
      atTop (𝓝 (bulkVector B x r ω)) :=
  Quenched.gaussian_partial_ae _ (coeff_summable x hr B)

theorem bulk_ae_readout :
    ⇑(bulkVector B x r) =ᵐ[Pstd] Readout.field id (fun j => traceValue x r (B.e j)) := by
  filter_upwards [bulk_series B x hr] with ω hw
  exact hw.limUnder_eq.symm

theorem bulkMean_tendsto :
    ∀ᵐ ω ∂freeSource, Tendsto
      (fun n => avg x r ((bulkTest B ω n).val ∘ chart)) atTop (𝓝 (bulkMean B x r ω)) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (bulk_series B x hr)] with ω hw
  change Tendsto (fun n => traceLinear x hr (bulkTest B ω n)) _ _
  simp only [bulkTest,map_sum,map_smul]
  exact hw

theorem bulk_joint :
    ∀ᵐ ω ∂freeSource, Tendsto
      (fun n => (observe (values (bulkTest B ω n)),avg x r ((bulkTest B ω n).val ∘ chart)))
      atTop (𝓝 (freeBulk B ω,bulkMean B x r ω)) := by
  have hs := Quenched.gaussian_partial_ae (bulk B.e) (bulk_summable B.e B.ortho)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs,bulkMean_tendsto B x hr] with ω hw ht
  have hb : Tendsto (fun n => observe (values (bulkTest B ω n))) atTop (𝓝 (freeBulk B ω)) := by
    simp_rw [bulkTest_field]
    have he : freeBulk B ω = (∑' j, Series.mode (GaussianSeries.coord j) (bulk B.e j) :
        Lp H0 2 Pstd) ω.1 := hw.limUnder_eq
    rw [he]
    exact hw
  exact hb.prodMk_nhds ht

theorem bulk_gaussian :
    (Pstd).map (bulkVector B x r) = gaussianReal 0 (‖traceVector x hr‖^2).toNNReal := by
  let v := fun j => traceValue x r (B.e j)
  rw [Measure.map_congr (bulk_ae_readout B x hr)]
  have h := FullField.projected_standard v (coeff_summable x hr B) (ContinuousLinearMap.id ℝ ℝ)
  change ((Pstd).map (Readout.field id v)).map id =
    gaussianReal 0 ⟨∑' j, v j ^ 2, _⟩ at h
  rw [Measure.map_id] at h
  rw [h]
  congr 1
  exact NNReal.eq ((coeff_square x hr B).tsum_eq.trans
    (Real.coe_toNNReal _ (sq_nonneg _)).symm)

theorem bulk_inner (y : ℝ) {s : ℝ} (hs : 0 < s) :
    ⟪bulkVector B x r,bulkVector B y s⟫_ℝ = ⟪traceVector x hr,traceVector y hs⟫_ℝ := by
  have ht (u : ℝ) {t : ℝ} (hu : 0 < t) :=
    (GaussianSeries.gaussian_mode_summable _ (coeff_summable u hu B)).hasSum.tendsto_sum_nat
  apply tendsto_nhds_unique ((ht x hr).inner (𝕜 := ℝ) (ht y hs))
  refine (coeff_sum x hr B y hs).tendsto_sum_nat.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_sum,Finset.sum_eq_single_of_mem i hi]
  · simp [Series.mode_inner,orthonormal_iff_ite.mp GaussianSeries.coord_orthonormal,
      RCLike.inner_apply,mul_comm]
  · intro j _ hji
    rw [Series.mode_inner,GaussianSeries.coord_orthonormal.2 hji.symm,zero_mul]

theorem bulk_uniform : ‖bulkVector B x r‖ ≤ traceConst := by
  have he := bulk_inner B x hr x hr
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
  exact (le_of_sq_le_sq he.le (norm_nonneg _)).trans (vector_bound x hr)

omit hr in
theorem mean_indep_bulkMean (r y s : ℝ) :
    IndepFun (bulkMean B x r) (harmonicMean y s) freeSource :=
  indepFun_prod₀ (Lp.aestronglyMeasurable (bulkVector B x r)).aemeasurable
    (Lp.aestronglyMeasurable (meanVector y s)).aemeasurable


theorem bulkMean_law :
    freeSource.map (bulkMean B x r) = gaussianReal 0 (‖traceVector x hr‖^2).toNNReal := by
  have hm : MeasurePreserving (@Prod.fst (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd :=
    measurePreserving_fst
  have hv : AEMeasurable (⇑(bulkVector B x r))
      (freeSource.map (@Prod.fst (ℕ → ℝ) (ℕ → ℝ))) := by
    rw [hm.map_eq]
    exact (Lp.memLp _).aemeasurable
  change freeSource.map (⇑(bulkVector B x r) ∘ Prod.fst) = _
  rw [← hv.map_map_of_aemeasurable hm.aemeasurable,hm.map_eq,bulk_gaussian B x hr]

theorem bulk_zero : (∫ ω, bulkVector B x r ω ∂Pstd) = 0 := by
  have hi : IdentDistrib (⇑(bulkVector B x r)) id Pstd
      (gaussianReal 0 (‖traceVector x hr‖^2).toNNReal) :=
    ⟨(Lp.memLp _).aemeasurable,measurable_id.aemeasurable,
      by rw [bulk_gaussian B x hr, Measure.map_id]⟩
  exact hi.integral_eq.trans integral_id_gaussianReal

omit hr in
theorem free_bulk_integral (r : ℝ) : MemLp (bulkMean B x r) 2 freeSource :=
  (Lp.memLp _).comp_measurePreserving
    (show MeasurePreserving (@Prod.fst (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd from
      measurePreserving_fst)

def fullMean (B : SmoothBasis) (x r : ℝ) (ω : FreeSample) :=
  bulkMean B x r ω + harmonicMean x r ω

omit hr in
theorem fullMean_mem (r : ℝ) : MemLp (fullMean B x r) 2 freeSource :=
  (free_bulk_integral B x r).add ((Lp.memLp (meanVector x r)).comp_measurePreserving
    (show MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd from
      measurePreserving_snd))

theorem full_mixed (y : ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    ProbabilityTheory.covariance (fullMean B x r)
      (fun ω : FreeSample => HarmonicMass.field ω.2 (t * chart y)) freeSource = mixed x r y t := by
  let Z := fun ω => HarmonicMass.field ω ((t:ℂ) * chart y)
  have hz : MemLp Z 2 Pstd :=
    HarmonicMass.point_memLp (by rwa [radial_norm y ht])
  have hm : MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd :=
    measurePreserving_snd
  have hz' : MemLp (fun ω : FreeSample => Z ω.2) 2 freeSource := hz.comp_measurePreserving hm
  have hh : MemLp (harmonicMean x r) 2 freeSource :=
    (Lp.memLp (meanVector x r)).comp_measurePreserving hm
  have hZ : (∫ ω : FreeSample, Z ω.2 ∂freeSource) = 0 := by
    have h : AEStronglyMeasurable Z (freeSource.map (@Prod.snd (ℕ → ℝ) (ℕ → ℝ))) := by
      rw [hm.map_eq];exact hz.1
    rw [← integral_map hm.aemeasurable h,hm.map_eq]
    exact HarmonicMass.field_mean (by rwa [radial_norm y ht])
  have hb : (∫ ω : FreeSample, bulkMean B x r ω * Z ω.2 ∂freeSource) = 0 := by
    unfold bulkMean freeSource
    rw [integral_prod_mul,bulk_zero B x hr,zero_mul]
  rw [← free_mixed x y hr ht ht',covariance_eq_sub (fullMean_mem B x r) hz',
    covariance_eq_sub hh hz',hZ,mul_zero,mul_zero,sub_zero,sub_zero]
  simp only [Pi.mul_apply,fullMean,add_mul]
  have h₁ : Integrable (fun ω => bulkMean B x r ω * Z ω.2) freeSource :=
    (free_bulk_integral B x r).integrable_mul hz'
  have h₂ : Integrable (fun ω => harmonicMean x r ω * Z ω.2) freeSource :=
    hh.integrable_mul hz'
  rw [integral_add h₁ h₂,hb,zero_add]


omit hr

/-- The trace of a compactly supported test vanishes identically at
sufficiently small radii for each fixed boundary point. -/
theorem trace_small (x : ℝ) (f : Test) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), traceValue x r f = 0 := by
  have hn : chart x ∉ tsupport f.val := by
    intro h
    exact (mem_ball_zero_iff.mp (inside f h)).ne (chart_real x)
  have h := (notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto
    (chart_cont (z := x) (by simp))
  obtain ⟨d,hd,he⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with r hr hrd
  rw [traceValue,avg]
  have hz : (∫ t in (0:ℝ)..π, (f.val ∘ chart) (circleMap x r t)) = 0 := by
    conv_rhs => rw [← intervalIntegral.integral_zero (a := 0) (b := π) (μ := volume)]
    apply intervalIntegral.integral_congr
    intro t _
    exact he (by rw [dist_eq_norm,radius x t hr]; exact hrd)
  rw [hz,mul_zero]

/-- Boundedness and density promote this to weak convergence in H₀¹. -/
theorem trace_weak (x : ℝ) (u : H0) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (ht : Tendsto s atTop (𝓝[>] 0)) :
    Tendsto (fun n => ⟪traceVector x (hs n),u⟫_ℝ) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc : 0 < traceConst := by unfold traceConst; positivity
  obtain ⟨f,hf⟩ := (dense_into.exists_dist_lt u (div_pos hε hc))
  filter_upwards [ht.eventually (trace_small x f)] with n hn
  have he : traceMap x (hs n) (into f) = 0 := (trace_apply x _ f).trans hn
  rw [dist_zero_right,trace_inner,← sub_zero (traceMap x (hs n) u),← he,← map_sub]
  apply ((traceMap x (hs n)).le_opNorm _).trans_lt
  apply (mul_le_mul_of_nonneg_right (trace_norm x (hs n)) (norm_nonneg _)).trans_lt
  rw [mul_comm,← lt_div_iff₀ hc,← dist_eq_norm]
  exact hf

end DiskDet.Semicircle
end
