import DiskDet.FullField
import DiskDet.FullFieldGaussian

/-! Theorem 1.3(iii). The weighted and target integrals are on the same
observation space. The test probe and the Gaussian tail bound are derived. -/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BoundedContinuousFunction NNReal ENNReal
namespace DiskDet.TwoCharge
open SequenceLaw Readout
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

def realize (v w : ℕ → E) (c : E) (z : Sample) : E :=
  addBlocks v w z.1 + z.2 • c

theorem measurable_realize (v w : ℕ → E) (c : E) : Measurable (realize v w c) :=
  ((measurable_addBlocks v w).comp measurable_fst).add (measurable_snd.smul measurable_const)

theorem realize_prod (v w : ℕ → E) (c : E) (μ ν : Measure TwoCharge.Seq)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (d : ℝ) :
    ((μ.prod ν).prod (constantLaw d)).map (realize v w c) =
      FullField.law (d^2) c (centered v w μ ν).toMeasure := by
  have hm := Measure.map_prod_map (μ.prod ν) (constantLaw d) (measurable_addBlocks v w) measurable_id
  rw [Measure.map_id] at hm
  rw [FullField.law, centered_eq]
  change _ = (((μ.prod ν).map (addBlocks v w)).prod (constantLaw d)).map _
  rw [hm, Measure.map_map (by fun_prop) ((measurable_addBlocks v w).prodMap measurable_id)]
  rfl

theorem centered_gaussian (v w : ℕ → E) (hv : Summable fun j => ‖v j‖^2)
    (hw : Summable fun j => ‖w j‖^2) (N M : ℕ) {p q b d : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hb : 0 < b) (hd : 0 < d) (χ : E →L[ℝ] ℝ) :
    ∃ r : ℝ≥0, (centered v w (mixed N p q) (mixed M b d)).toMeasure.map χ = gaussianReal 0 r := by
  obtain ⟨r, hr⟩ := FullField.mixed_gaussian v hv N hp hq χ
  obtain ⟨s, hs⟩ := FullField.mixed_gaussian w hw M hb hd χ
  refine ⟨r + s, ?_⟩
  have h := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := r) (v₂ := s)
  rw [zero_add, ← hr, ← hs] at h
  rw [← h, centered, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod,
    Measure.map_map χ.continuous.measurable (by fun_prop), Measure.conv,
    Measure.map_prod_map _ _ χ.continuous.measurable χ.continuous.measurable,
    Measure.map_map (by fun_prop) (χ.continuous.measurable.prodMap χ.continuous.measurable)]
  congr 1
  funext z
  exact map_add χ z.1 z.2

/-- Full measure convergence on boundedly supported continuous tests. Both
cutoffs can be zero, and neither is required to dominate the other. -/
theorem full_limit (v w : ℕ → E) (hv : Summable fun j => ‖v j‖^2)
    (hw : Summable fun j => ‖w j‖^2) (c : E) (hc : c ≠ 0) {p q b d : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hb : 0 < b) (hd : 0 < d)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {N M : ι → ℕ} (hN : Tendsto N l atTop) (hM : Tendsto M l atTop)
    (F : E →ᵇ ℝ) (hF : Bornology.IsBounded (Function.support F)) :
    Tendsto (fun i => ∫ y, F y ∂((reference p b).withDensity
      (tilt (N i) (M i) p q b d)).map (realize v w c)) l
      (𝓝 (∫ y, F y ∂(reference q d).map (realize v w c))) := by
  obtain ⟨f, _, hf⟩ := exists_dual_vector ℝ c hc
  let χ : E →L[ℝ] ℝ := ‖c‖⁻¹ • f
  have hχ : χ c = 1 := by simp [χ, hf, norm_ne_zero_iff.mpr hc]
  simp_rw [weighted_reference _ _ hp hq hb hd, reference, realize_prod]
  exact FullField.integral_tendsto (centered_limit v w hv hw hp hq hb hd hN hM) χ hχ
    (fun i => centered_gaussian v w hv hw _ _ hp hq hb hd χ) (d^2) F hF

end
end DiskDet.TwoCharge
