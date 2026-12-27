import DiskDet.GaussianSeries
import DiskDet.Readout
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Kernel.Condexp
import Mathlib.Probability.Martingale.Convergence

/-! Almost-sure convergence of the full sequence of auxiliary Gaussian cutoffs, and
weak convergence of the field laws at a fixed auxiliary realization. -/

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal BigOperators

namespace DiskDet.Quenched
noncomputable section

local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

private theorem distance_converges (v : ℕ → E) (hv : Summable (fun j => ‖v j‖ ^ 2)) (a : E) :
    ∀ᵐ x ∂Pstd, ∃ c : ℝ, Tendsto (fun n => ‖(∑ j ∈ Finset.range n, x j • v j) - a‖)
      atTop (𝓝 c) := by
  let X : ℕ → Ω → E := fun j x => x j • v j
  have hX (j) : StronglyMeasurable (X j) :=
    ((measurable_pi_apply j).smul measurable_const).stronglyMeasurable
  let G := Filtration.natural X hX
  let S : ℕ → Ω → E := fun n x => (∑ j ∈ Finset.range (n+1), X j x) - a
  have had : Adapted G S := by
    intro n
    apply StronglyMeasurable.sub _ stronglyMeasurable_const
    exact (Finset.range (n+1)).stronglyMeasurable_fun_sum fun j hj =>
      ((Filtration.adapted_natural hX) j).mono (G.mono (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  have hL (n) : Integrable (fun x : Ω => ∑ j ∈ Finset.range n, x j • v j) Pstd :=
    ((Lp.memLp _).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).congr (GaussianSeries.partial_ae v n)
  have hS (n) : Integrable (S n) Pstd := (hL (n+1)).sub (integrable_const a)
  have law (j : ℕ) : IdentDistrib (fun x : Ω => x j) id Pstd (gaussianReal 0 1) := by
    refine ⟨(measurable_pi_apply j).aemeasurable, measurable_id.aemeasurable, ?_⟩
    rw [Measure.map_id]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) j).map_eq
  have hXi (j) : Integrable (X j) Pstd :=
    ((law j).integrable_iff.mpr ((memLp_id_gaussianReal' 2 (by norm_num)).integrable (by norm_num))).smul_const _
  have hind : iIndepFun X Pstd :=
    iIndepFun_infinitePi (μ := fun _ : ℕ => gaussianReal 0 1)
      (X := fun j (t : ℝ) => t • v j) (fun _ => measurable_id.smul measurable_const)
  have hzero (j) : ∫ x, X j x ∂Pstd = 0 := by
    change (∫ x : Ω, x j • v j ∂Pstd) = 0
    rw [integral_smul_const, (law j).integral_eq]
    simp only [id_eq, integral_id_gaussianReal, zero_smul]
  have hcond (n) : Pstd[S (n+1)|G n] =ᵐ[Pstd] S n := by
    have hstep : S (n+1) = S n + X (n+1) := by
      funext x
      simp only [S, Pi.add_apply, Finset.sum_range_succ (n := n+1)]
      abel
    rw [hstep]
    have hz := hind.condExp_natural_ae_eq_of_lt hX (Nat.lt_succ_self n)
    rw [hzero] at hz
    have hp := condExp_add (hS n) (hXi (n+1)) (G n)
    rw [condExp_of_stronglyMeasurable (G.le n) (had n) (hS n)] at hp
    filter_upwards [hp, hz] with x hh hx
    exact hh.trans (by change S n x + Pstd[X (n+1)|G n] x = _; rw [hx]; simp)
  have hsub : Submartingale (fun n x => ‖S n x‖) G Pstd := by
    refine submartingale_nat (fun n => (had n).norm) (fun n => (hS n).norm) ?_
    intro n
    filter_upwards [hcond n, condExp_ae_eq_integral_condExpKernel (G.le n) (hS (n+1)),
      condExp_ae_eq_integral_condExpKernel (G.le n) (hS (n+1)).norm] with x hx hy hz
    rw [← hx, hy, hz]
    exact norm_integral_le_integral_norm _
  obtain ⟨K, hK⟩ := (GaussianSeries.gaussian_mode_summable v hv).hasSum.tendsto_sum_nat.nnnorm.bddAbove_range
  have hbound (n) : eLpNorm (fun x => ‖S n x‖) 1 Pstd ≤ (↑(K + ‖a‖₊) : ℝ≥0∞) := by
    rw [eLpNorm_norm]
    refine (eLpNorm_sub_le (hL (n+1)).1 aestronglyMeasurable_const le_rfl).trans ?_
    rw [ENNReal.coe_add, eLpNorm_const a one_ne_zero (NeZero.ne Pstd), measure_univ, ENNReal.one_rpow, mul_one]
    apply add_le_add_right
    refine (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2) (hL (n+1)).1).trans ?_
    rw [← eLpNorm_congr_ae (GaussianSeries.partial_ae v (n+1)), ← Lp.enorm_def]
    exact ENNReal.coe_le_coe.mpr (hK (Set.mem_range_self (n+1)))
  filter_upwards [hsub.exists_ae_tendsto_of_bdd hbound] with x hx
  obtain ⟨c, hc⟩ := hx
  exact ⟨c, (tendsto_add_atTop_iff_nat 1).mp hc⟩

/-- In a separable Hilbert realization of the Gaussian series, every ordinary
partial sum (including those between the indices of any extracted subsequence)
converges to the same probability-space L² representative almost surely. -/
theorem gaussian_partial_ae (v : ℕ → E) (hv : Summable (fun j => ‖v j‖^2)) :
    ∀ᵐ x ∂Pstd, Tendsto (fun n => ∑ j ∈ Finset.range n, x j • v j) atTop
      (𝓝 ((∑' j, Series.mode (GaussianSeries.coord j) (v j) : Lp E 2 Pstd) x)) := by
  let headSum := fun n (x : Ω) => ∑ j ∈ Finset.range n, x j • v j
  let limit := (∑' j, Series.mode (GaussianSeries.coord j) (v j) : Lp E 2 Pstd)
  obtain ⟨s, hs, hseq⟩ := GaussianSeries.exists_subsequence_partial_ae v hv
  filter_upwards [hseq, ae_all_iff.mpr (fun k => distance_converges v hv (denseSeq E k))] with x hx hall
  have hd (k) : Tendsto (fun n => dist (headSum n x) (denseSeq E k)) atTop
      (𝓝 (dist (limit x) (denseSeq E k))) := by
    obtain ⟨c, hc⟩ := hall k
    have h1 : Tendsto (fun n => dist (headSum n x) (denseSeq E k)) atTop (𝓝 c) := by
      simpa only [dist_eq_norm] using hc
    have h2 : Tendsto (fun n => dist (headSum (s n) x) (denseSeq E k)) atTop
        (𝓝 (dist (limit x) (denseSeq E k))) := hx.dist tendsto_const_nhds
    rwa [tendsto_nhds_unique (h1.comp hs.tendsto_atTop) h2] at h1
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq E) (limit x) (ε/3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hd k) (ε/3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hh := hN n hn
  rw [Real.dist_eq] at hh
  have := dist_triangle (headSum n x) (denseSeq E k) (limit x)
  rw [dist_comm (denseSeq E k) (limit x)] at this
  linarith [le_abs_self (dist (headSum n x) (denseSeq E k) - dist (limit x) (denseSeq E k))]

/-- Push the residual field law forward by the fixed value of the conditional mean. -/
def translateLaw (μ : ProbabilityMeasure E) (t : E) : ProbabilityMeasure E :=
  μ.map (f := fun g => g + t) (measurable_id.add measurable_const).aemeasurable

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem translateLaw_tendsto (μ : ProbabilityMeasure E) {t : ℕ → E} {u : E}
    (h : Tendsto t atTop (𝓝 u)) :
    Tendsto (fun n => translateLaw μ (t n)) atTop (𝓝 (translateLaw μ u)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro F
  have mapped (z : E) : ∫ y, F y ∂(translateLaw μ z : Measure E) =
      ∫ g, F (g + z) ∂(μ : Measure E) :=
    integral_map (by fun_prop : AEMeasurable (fun g : E => g+z) (μ : Measure E))
      F.continuous.aestronglyMeasurable
  simp only [mapped]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
  · exact fun n => (F.continuous.measurable.comp (measurable_id.add measurable_const)).aestronglyMeasurable
  · exact integrable_const _
  · exact fun n => ae_of_all _ fun g => F.norm_coe_le_norm _
  · exact ae_of_all _ fun g => F.continuous.continuousAt.tendsto.comp (tendsto_const_nhds.add h)

/-- For almost every auxiliary Gaussian sequence, changing its coefficient on
the first n modes gives weak convergence of the conditional laws. The same
exceptional set works for all coefficients and every residual probability law,
including a law selected after fixing the auxiliary and boundary data. -/
theorem conditional_field_limit (v : ℕ → E) (hv : Summable (fun j => ‖v j‖ ^ 2)) :
    ∀ᵐ x ∂Pstd, ∀ (a b : ℝ) (μ : ProbabilityMeasure E),
      let ψ := Readout.field id v x
      Tendsto (fun n => translateLaw μ (a • ψ + (b-a) • Readout.partialSum v n x))
        atTop (𝓝 (translateLaw μ (b • ψ))) := by
  filter_upwards [gaussian_partial_ae v hv] with x hx
  intro a b μ
  have hψ : Readout.field id v x = _ := hx.limUnder_eq
  dsimp only
  apply translateLaw_tendsto
  rw [hψ]
  convert tendsto_const_nhds.add (hx.const_smul (b-a)) using 1
  simp [sub_smul]

end
end DiskDet.Quenched
