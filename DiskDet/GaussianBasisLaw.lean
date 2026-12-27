import DiskDet.BasisEnergy
import DiskDet.GaussianSeries

/-! # The law of the Hilbert-valued disk field is independent of the energy basis

We realize the series on the countable product of real standard Gaussians.
Its characteristic function only involves the adjoint of the inclusion. This
identifies the entire Borel law, including when different bases are used to
build the two Gaussian series on the same coordinate space.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace Topology BigOperators
namespace DiskDet.GaussianBasisLaw
noncomputable section
local notation "Pstd" => Loops.coordinateLaw 1

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private theorem one_char (j : ℕ) (a : ℝ) :
    ∫ x, Complex.exp ((a : ℂ) * (x j : ℝ) * Complex.I) ∂Pstd =
      Complex.exp (-(a : ℂ) ^ 2 / 2) := by
  have h := (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) j).map_eq
  have hc := charFun_gaussianReal (μ := 0) (v := 1) a
  rw [← h, charFun_apply_real, integral_map (measurable_pi_apply j).aemeasurable
    (by fun_prop)] at hc
  simpa [neg_div, Loops.coordinateLaw] using hc

omit [CompleteSpace F] in
theorem partial_char (n : ℕ) (v : ℕ → F) (t : F) :
    ∫ x, Complex.exp ((⟪∑ j ∈ Finset.range n, x j • v j, t⟫_ℝ : ℂ) * Complex.I) ∂Pstd =
      Complex.exp (-((∑ j ∈ Finset.range n, ⟪v j, t⟫_ℝ ^ 2 : ℝ) : ℂ) / 2) := by
  let a := fun j => ⟪v j, t⟫_ℝ
  let phase := fun (i : Fin n) (r : ℝ) => Complex.exp ((a i : ℂ) * r * Complex.I)
  have allIndep : iIndepFun (fun j : ℕ => fun x : ℕ → ℝ => x j) Pstd :=
    iIndepFun_infinitePi (μ := fun _ : ℕ => gaussianReal 0 1)
      (X := fun (_ : ℕ) (r : ℝ) => r) (fun _ => measurable_id)
  have hind : iIndepFun (fun j : Fin n => fun x : ℕ → ℝ => x j) Pstd :=
    allIndep.precomp Fin.val_injective
  have hsplit (x : ℕ → ℝ) :
      Complex.exp ((⟪∑ j ∈ Finset.range n, x j • v j, t⟫_ℝ : ℂ) * Complex.I) =
        ∏ i : Fin n, phase i (x i) := by
    unfold phase a
    rw [sum_inner, ← Fin.sum_univ_eq_sum_range, Complex.ofReal_sum, Finset.sum_mul,
      Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    rw [real_inner_smul_left, Complex.ofReal_mul, mul_comm (x i : ℂ)]
  simp_rw [hsplit]
  rw [hind.integral_fun_prod_comp (f := phase) (fun i => (measurable_pi_apply i.val).aemeasurable)
    (fun i => by unfold phase; fun_prop)]
  simp only [phase, one_char]
  rw [← Complex.exp_sum, ← Fin.sum_univ_eq_sum_range, Complex.ofReal_sum,
    ← Finset.sum_div, ← Finset.sum_neg_distrib]
  simp [a]

variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

/-- The actual law of the series in the Hilbert space of observed fields. -/
def seriesLaw (v : ℕ → F) : Measure F :=
  (Pstd).map (⇑(∑' j, Series.mode (GaussianSeries.coord j) (v j) : Lp F 2 Pstd))

omit [SecondCountableTopology F] in
/-- The characteristic function of the Gaussian field associated with a
Hilbert-Schmidt map from the energy space is determined by the adjoint. -/
theorem charFun_seriesLaw (T : E →L[ℝ] F) (b : HilbertBasis ℕ ℝ E)
    (hsum : Summable (fun i => ‖T (b i)‖ ^ 2)) (t : F) :
    charFun (seriesLaw (fun i => T (b i))) t =
      Complex.exp (-(‖T.adjoint t‖ ^ 2 : ℝ) / (2 : ℂ)) := by
  let v := fun i => T (b i)
  let S : Lp F 2 Pstd := ∑' j, Series.mode (GaussianSeries.coord j) (v j)
  obtain ⟨s, hs, hlim⟩ := GaussianSeries.exists_subsequence_partial_ae v hsum
  have htest : Continuous (fun y : F => Complex.exp ((⟪y, t⟫_ℝ : ℂ) * Complex.I)) := by
    fun_prop
  have hint :
      Tendsto (fun n => ∫ x, Complex.exp
        ((⟪∑ j ∈ Finset.range (s n), x j • v j, t⟫_ℝ : ℂ) * Complex.I) ∂Pstd)
        atTop (𝓝 (charFun (seriesLaw v) t)) := by
    rw [seriesLaw, charFun_apply, integral_map (Lp.aestronglyMeasurable S).aemeasurable
      htest.aestronglyMeasurable]
    apply tendsto_integral_filter_of_norm_le_const
    · refine Eventually.of_forall fun n => ?_
      have hpartial : Continuous (fun x : ℕ → ℝ => ∑ j ∈ Finset.range (s n), x j • v j) :=
        continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const
      exact (htest.comp hpartial).aestronglyMeasurable
    · exact ⟨1, Eventually.of_forall fun _ =>
        ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le⟩
    · filter_upwards [hlim] with x hx
      exact htest.continuousAt.tendsto.comp hx
  have hvar : HasSum (fun i => ⟪v i, t⟫_ℝ ^ 2) (‖T.adjoint t‖ ^ 2) := by
    convert BasisEnergy.covariance_hasSum T b t t using 1
    · funext i
      rw [sq, real_inner_comm t (T (b i))]
    · exact (real_inner_self_eq_norm_sq _).symm
  have cont : Continuous (fun r : ℝ => Complex.exp (-(r : ℂ) / 2)) := by fun_prop
  simp only [partial_char] at hint
  exact tendsto_nhds_unique hint
    (cont.continuousAt.tendsto.comp (hvar.tendsto_sum_nat.comp hs.tendsto_atTop))

/-- Once the squared-norm estimate holds in one basis, using another
countable Hilbert basis gives exactly the same Gaussian Borel measure. -/
theorem seriesLaw_eq_of_basis (T : E →L[ℝ] F) (b c : HilbertBasis ℕ ℝ E)
    (hsum : Summable (fun i => ‖T (b i)‖ ^ 2)) :
    seriesLaw (fun i => T (b i)) = seriesLaw (fun i => T (c i)) := by
  letI (v : ℕ → F) : IsFiniteMeasure (seriesLaw v) := by unfold seriesLaw; infer_instance
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_seriesLaw T b hsum, charFun_seriesLaw T c
    (BasisEnergy.hasSum_of_basis T b c hsum).summable]

end
end DiskDet.GaussianBasisLaw
