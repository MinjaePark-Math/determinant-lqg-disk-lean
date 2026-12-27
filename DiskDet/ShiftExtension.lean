import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # Extending a uniform shift estimate from finite observations

Finite cylinders form a generating algebra. Approximating events for the sum of two
finite measures controls the two errors at once and preserves the constant in the estimate.
-/

open Filter MeasureTheory Set
open scoped Topology symmDiff

namespace DiskDet.ShiftExtension

private theorem bound_cylinder (μ ν : Measure (ℕ → ℝ)) (C : ℝ)
    (h : ∀ (n : ℕ) (A : Set (Fin n → ℝ)), MeasurableSet A →
      ν.real ((fun (x : ℕ → ℝ) (i : Fin n) => x i) ⁻¹' A) ≤
        C * Real.sqrt (μ.real ((fun (x : ℕ → ℝ) (i : Fin n) => x i) ⁻¹' A)))
    {s : Set (ℕ → ℝ)} (hs : s ∈ measurableCylinders (fun _ : ℕ => ℝ)) :
    ν.real s ≤ C * Real.sqrt (μ.real s) := by
  obtain ⟨I, A, hm, rfl⟩ := (mem_measurableCylinders s).mp hs
  let n := I.sup id + 1
  let j (i : I) : Fin n := ⟨i.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩
  let R := fun (x : Fin n → ℝ) (i : I) => x (j i)
  have hR : Measurable R := measurable_pi_lambda _ fun i => measurable_pi_apply (j i)
  exact h n (R ⁻¹' A) (hm.preimage hR)

/-- The same square-root estimate on the masses of all measurable events follows from
a single constant valid for every finite prefix. The measures need only be finite. -/
theorem bound_of_prefix_bound (μ ν : Measure (ℕ → ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (C : ℝ) (h : ∀ (n : ℕ) (A : Set (Fin n → ℝ)), MeasurableSet A →
      ν.real ((fun (x : ℕ → ℝ) (i : Fin n) => x i) ⁻¹' A) ≤
        C * Real.sqrt (μ.real ((fun (x : ℕ → ℝ) (i : Fin n) => x i) ⁻¹' A)))
    {s : Set (ℕ → ℝ)} (hs : MeasurableSet s) : ν.real s ≤ C * Real.sqrt (μ.real s) := by
  classical
  have dense := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite (μ + ν)
    (isSetAlgebra_measurableCylinders (α := fun _ : ℕ => ℝ)) generateFrom_measurableCylinders.symm
  choose t ht herror using fun n : ℕ =>
    dense.approx s hs (measure_ne_top _ _) (1 / ((n : ℝ) + 1)) (by positivity)
  have conv (ρ : Measure (ℕ → ℝ)) [IsFiniteMeasure ρ] (hρ : ρ ≤ μ + ν) :
      Tendsto (fun n => ρ.real (t n)) atTop (𝓝 (ρ.real s)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.dist_eq, abs_sub_comm]
    apply (abs_measureReal_sub_le_measureReal_symmDiff hs.nullMeasurableSet
      (dense.measurable _ (ht n)).nullMeasurableSet).trans
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (hρ (s ∆ t n))).trans
      (ENNReal.toReal_lt_of_lt_ofReal (herror n)).le
  apply le_of_tendsto_of_tendsto' (conv ν (Measure.le_add_left le_rfl)) (tendsto_const_nhds.mul
    (Real.continuous_sqrt.continuousAt.tendsto.comp (conv μ (Measure.le_add_right le_rfl))))
  exact fun n => bound_cylinder μ ν C h (ht n)

/-- The uniform finite-prefix bound implies absolute continuity on the entire
sequence space, including arbitrary subsets of null measurable events. -/
theorem absoluteContinuous_of_prefix_bound (μ ν : Measure (ℕ → ℝ))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (C : ℝ)
    (h : ∀ (n : ℕ) (A : Set (Fin n → ℝ)), MeasurableSet A →
      ν.real ((fun (x : ℕ → ℝ) (i : Fin n) => x i) ⁻¹' A) ≤
        C * Real.sqrt (μ.real ((fun (x : ℕ → ℝ) (i : Fin n) => x i) ⁻¹' A))) : ν ≪ μ := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hzero
  have hbound := bound_of_prefix_bound μ ν C h hs
  rw [(measureReal_eq_zero_iff (measure_ne_top μ s)).mpr hzero, Real.sqrt_zero, mul_zero] at hbound
  exact (measureReal_eq_zero_iff (measure_ne_top ν s)).mp (le_antisymm hbound measureReal_nonneg)

end DiskDet.ShiftExtension
