import DiskDet.Loops
import DiskDet.Series
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Independence.Integration

/-! The Gaussian cutoff series with its coordinates realized on the canonical
countable product of standard normals. -/

open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace BigOperators Topology

namespace DiskDet.GaussianSeries
noncomputable section

local notation "Pstd" => Loops.coordinateLaw 1

private theorem coordLaw (i : ℕ) :
    IdentDistrib (fun x : ℕ → ℝ => x i) id Pstd (gaussianReal 0 1) := by
  refine ⟨(measurable_pi_apply i).aemeasurable, measurable_id.aemeasurable, ?_⟩
  rw [Measure.map_id]
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) i).map_eq

private theorem coord_memLp (i : ℕ) : MemLp (fun x : ℕ → ℝ => x i) 2 Pstd :=
  (coordLaw i).memLp_iff.mpr (memLp_id_gaussianReal' 2 (by norm_num))

/-- The actual coordinate evaluation as an element of the real probability L² space. -/
def coord (i : ℕ) : Lp ℝ 2 Pstd := (coord_memLp i).toLp (fun x : ℕ → ℝ => x i)

theorem coord_orthonormal : Orthonormal ℝ coord := by
  rw [orthonormal_iff_ite]
  intro i j
  have hi := (coord_memLp i).coeFn_toLp
  have hj := (coord_memLp j).coeFn_toLp
  have hinner : ⟪coord i, coord j⟫_ℝ = ∫ x : ℕ → ℝ, x i * x j ∂Pstd := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hi,hj] with x hxi hxj
    change ⟪(coord_memLp i).toLp _ x, (coord_memLp j).toLp _ x⟫_ℝ = _
    rw [hxi, hxj]
    simp [RCLike.inner_apply, mul_comm]
  rw [hinner]
  split_ifs with hij
  · subst j
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at hv
    have hs := ((coordLaw i).comp (u := fun z : ℝ => z^2) (by fun_prop)).integral_eq
    simpa only [Function.comp_apply, id_eq, ← sq, integral_id_gaussianReal, sub_zero,
      NNReal.coe_one] using hs.trans (by simpa only [id_eq, integral_id_gaussianReal, sub_zero] using hv)
  · have hind : iIndepFun (fun i : ℕ => fun x : ℕ → ℝ => x i) Pstd :=
      iIndepFun_infinitePi (μ := fun _ : ℕ => gaussianReal 0 1)
        (X := fun (_ : ℕ) (z : ℝ) => z) (fun _ => measurable_id)
    have hm (k : ℕ) : (∫ x : ℕ → ℝ, x k ∂Pstd) = 0 :=
      (coordLaw k).integral_eq.trans integral_id_gaussianReal
    rw [(hind.indepFun hij).integral_fun_mul_eq_mul_integral
      (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable,
      hm, zero_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Square summability of the deterministic mode images is sufficient for
convergence of the actual independent Gaussian series in mean square. -/
theorem gaussian_mode_summable (v : ℕ → E) (hv : Summable (fun j => ‖v j‖ ^ 2)) :
    Summable (fun j => Series.mode (coord j) (v j)) :=
  Series.mode_summable coord coord_orthonormal v hv

omit [CompleteSpace E] in
/-- Coercing the finite L² sum to functions gives the ordinary random
partial sum outside a null set. -/
theorem partial_ae (v : ℕ → E) (n : ℕ) :
    (fun x => (∑ j ∈ Finset.range n, Series.mode (coord j) (v j)) x) =ᵐ[Pstd]
    (fun x : ℕ → ℝ => ∑ j ∈ Finset.range n, x j • v j) := by
  induction n with
  | zero =>
    simpa only [Finset.range_zero, Finset.sum_empty] using
      (Lp.coeFn_zero E 2 Pstd)
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    filter_upwards [ih, Lp.coeFn_add (∑ j ∈ Finset.range n, Series.mode (coord j) (v j))
      (Series.mode (coord n) (v n)), (ContinuousLinearMap.toSpanSingleton ℝ (v n)).coeFn_compLp (coord n),
      (coord_memLp n).coeFn_toLp] with x hx hadd hmode hcoord
    calc
      _ = (∑ j ∈ Finset.range n, Series.mode (coord j) (v j)) x + Series.mode (coord n) (v n) x := hadd
      _ = (∑ j ∈ Finset.range n, x j • v j) + (coord n x) • v n := by rw [hx]; exact congrArg _ hmode
      _ = _ := by change (∑ j ∈ Finset.range n, x j • v j) + (coord_memLp n).toLp _ x • v n = _; rw [hcoord]

/-- The ordinary finite coordinate reconstructions converge in probability to
the canonical Hilbert-valued series. -/
theorem partial_tendstoInMeasure (v : ℕ → E) (hv : Summable (fun j => ‖v j‖ ^ 2)) :
    TendstoInMeasure Pstd (fun n (x : ℕ → ℝ) => ∑ j ∈ Finset.range n, x j • v j)
      atTop (∑' j, Series.mode (coord j) (v j) : Lp E 2 Pstd) :=
  (tendstoInMeasure_of_tendsto_Lp (gaussian_mode_summable v hv).hasSum.tendsto_sum_nat).congr_left
    (partial_ae v)

/-- A single deterministic increasing subsequence realizes the series almost
surely as the limit of ordinary finite coordinate reconstructions. -/
theorem exists_subsequence_partial_ae (v : ℕ → E) (hv : Summable (fun j => ‖v j‖ ^ 2)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ x ∂Pstd,
      Tendsto (fun n => ∑ j ∈ Finset.range (s n), x j • v j) atTop
        (𝓝 ((∑' j, Series.mode (coord j) (v j)) x)) :=
  (partial_tendstoInMeasure v hv).exists_seq_tendsto_ae

/-- The squared L² cutoff error for the common Gaussian coupling, with the
two precisions entering through their standard deviations a and b. -/
theorem gaussian_cutoff_mean_square (v : ℕ → E) (hv : Summable (fun j => ‖v j‖ ^ 2))
    (a b : ℝ) (n : ℕ) :
    ‖(a-b) • (∑' j, Series.mode (coord (j+n)) (v (j+n)))‖ ^ 2 =
      (a-b)^2 * ∑' j, ‖v (j+n)‖^2 :=
  Series.cutoff_mean_square coord coord_orthonormal v hv a b n

/-- The source field with the first n coordinates replaced by their target-scale
values, using the same normal variables at both scales. -/
def cutoff (v : ℕ → E) (a b : ℝ) (n : ℕ) : Lp E 2 Pstd :=
  a • (∑' j, Series.mode (coord j) (v j)) +
  (b-a) • ∑ j ∈ Finset.range n, Series.mode (coord j) (v j)

theorem cutoff_sub_target (v : ℕ → E) (hv : Summable (fun j => ‖v j‖^2)) (a b : ℝ) (n : ℕ) :
    cutoff v a b n - b • (∑' j, Series.mode (coord j) (v j)) =
      (a-b) • ∑' j, Series.mode (coord (j+n)) (v (j+n)) := by
  unfold cutoff
  rw [← (gaussian_mode_summable v hv).sum_add_tsum_nat_add n]
  simp only [sub_smul, smul_add]
  abel

/-- Mean squared distance of the finite-cutoff sample from its full target. -/
theorem cutoff_error (v : ℕ → E) (hv : Summable (fun j => ‖v j‖^2)) (a b : ℝ) (n : ℕ) :
    ‖cutoff v a b n - b • (∑' j, Series.mode (coord j) (v j))‖^2 =
      (a-b)^2 * ∑' j, ‖v (j+n)‖^2 := by
  rw [cutoff_sub_target v hv, gaussian_cutoff_mean_square v hv]

/-- Convergence to the target Gaussian series in the actual probability L² norm. -/
theorem cutoff_tendsto (v : ℕ → E) (hv : Summable (fun j => ‖v j‖^2)) (a b : ℝ) :
    Tendsto (cutoff v a b) atTop (𝓝 (b • ∑' j, Series.mode (coord j) (v j))) := by
  have h := (gaussian_mode_summable v hv).hasSum.tendsto_sum_nat.const_smul (b-a)
  have h' := tendsto_const_nhds.add (f := fun _ : ℕ => a • (∑' j, Series.mode (coord j) (v j))) h
  change Tendsto (fun n => cutoff v a b n) _ _
  simpa only [cutoff, sub_smul, add_sub_cancel] using h'

end
end DiskDet.GaussianSeries
