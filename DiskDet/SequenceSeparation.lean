import DiskDet.BlockSeparation
import DiskDet.HeadSections

/-! # Dimension-free separation on the full sequence space -/
open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped ENNReal NNReal Topology RealInnerProductSpace symmDiff
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
noncomputable section
namespace DiskDet.GaussianDistance

open DiskDet.SequenceLaw

theorem replace_event {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (A C B : Set X) :
    μ A * μ B ≤ μ C * μ B + μ (A ∆ C) := by
  have h : μ A ≤ μ C + μ (A ∆ C) := by
    apply le_trans _ (measure_union_le _ _)
    apply measure_mono
    intro x hx
    by_cases hc : x ∈ C
    · exact Or.inl hc
    · exact Or.inr (Or.inl ⟨hx,hc⟩)
  apply (mul_le_mul' h (le_refl (μ B))).trans
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right' prob_le_one)

theorem estimate {A B C : Set (ℕ → ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : C ∈ measurableCylinders (fun _ : ℕ => ℝ)) {K : ℝ≥0∞}
    (h : ∀ (n : ℕ) (z : ℕ → ℝ), block (2*n) (fiber (2*n) A z) *
      block (2*n) (fiber (2*n) B z) ≤ K) :
    law C * law B ≤ K + law (A ∆ C) := by
  obtain ⟨n,hn⟩ := fixed_section hC
  have hm := (Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite law
    (isSetAlgebra_measurableCylinders (α := fun _ : ℕ => ℝ))
    generateFrom_measurableCylinders.symm).measurable _ hC
  rw [by_section (2*n) hB,by_section (2*n) (hA.symmDiff hm)]
  apply (lintegral_const_mul_le _ _).trans
  have hi : (∫⁻ _ : ℕ → ℝ, K ∂law) = K := by simp
  nth_rw 1 [← hi]
  rw [← lintegral_add_left measurable_const]
  apply lintegral_mono
  intro z
  rw [← hn z]
  apply (replace_event _ _ (fiber (2*n) A z) _).trans
  rw [symmDiff_comm]
  exact add_le_add (h n z) le_rfl

/-- Events separated under changes of any finite number of mode pairs satisfy
the same product bound as a pair of subsets of a finite Gaussian space. -/
theorem separation {A B : Set (ℕ → ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {R b : ℝ} (hb : 0 ≤ b)
    (hab : ∀ (n : ℕ) (z : ℕ → ℝ) (x y : Fin (2*n) → ℝ),
      joinBlocks (x,z) ∈ A → joinBlocks (y,z) ∈ B → R ≤ dist (pack y) (pack x)) :
    law A * law B ≤ ex ((b*len)^2 / 2 - b*R) := by
  let K := ex ((b*len)^2 / 2 - b*R)
  have h (n : ℕ) (z : ℕ → ℝ) : block (2*n) (fiber (2*n) A z) *
      block (2*n) (fiber (2*n) B z) ≤ K :=
    finite_separation (fiber_meas _ hA _) (fiber_meas _ hB _) hb
      (fun x hx y hy => hab n z x y hx hy)
  have dense := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite law
    (isSetAlgebra_measurableCylinders (α := fun _ : ℕ => ℝ)) generateFrom_measurableCylinders.symm
  have h0 := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have hl := ((tendsto_const_nhds (x := K)).add h0).add h0
  rw [ENNReal.ofReal_zero,add_zero,add_zero] at hl
  apply ge_of_tendsto' hl
  intro m
  obtain ⟨C,hC,hε⟩ := dense.approx A hA (measure_ne_top _ _) (1 / ((m:ℝ)+1)) (by positivity)
  exact (replace_event law A C B).trans (add_le_add
    ((estimate hA hB hC h).trans (add_le_add le_rfl hε.le)) hε.le)

end DiskDet.GaussianDistance

