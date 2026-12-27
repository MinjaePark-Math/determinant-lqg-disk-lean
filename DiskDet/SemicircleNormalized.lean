import DiskDet.SemicircleLebesgue

/-! # The normalized length identification below the second-moment threshold

The approximants are the half-plane semicircle lengths for the full disk
field after adding the conformal background-charge term. The limiting
measure is a deterministic multiple of the radial circle chaos. -/
open MeasureTheory Real Filter Topology Set
open scoped ENNReal
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.Chart UniformEmbedding
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => FreeSample
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

open scoped NNReal BoundedContinuousFunction
local instance : Nonempty Boundary := ⟨pole⟩
local notation "M" => FiniteMeasure Boundary
variable (B : SmoothBasis) {a : ℝ} {v : ℕ → ℝ}

theorem test_order {ν μ : M} (h : (ν : Measure Boundary) ≤ (μ : Measure Boundary))
    (f : Boundary →ᵇ ℝ≥0) : ν.testAgainstNN f ≤ μ.testAgainstNN f := by
  apply ENNReal.coe_le_coe.mp
  rw [FiniteMeasure.testAgainstNN_coe_eq,FiniteMeasure.testAgainstNN_coe_eq]
  exact lintegral_mono' h le_rfl

theorem squeeze_weak {ρ ν : ℕ → M} {μ : M} (hv : Tendsto v atTop (𝓝 0))
    (ht : Tendsto ν atTop (𝓝 μ))
    (h : ∀ i, (↑(stretch a (-2*v i) • ν i) : Measure Boundary) ≤ (ρ i : Measure Boundary) ∧
      (ρ i : Measure Boundary) ≤ (↑(stretch a (2*v i) • ν i) : Measure Boundary)) :
    Tendsto ρ atTop (𝓝 (stretch a 0 • μ)) := by
  apply FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mpr
  intro f
  have hi := FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mp ht f
  have hx (c : ℝ) : Tendsto (fun i => (stretch a (c*v i) • ν i).testAgainstNN f)
      atTop (𝓝 ((stretch a 0 • μ).testAgainstNN f)) := by
    simp only [FiniteMeasure.smul_testAgainstNN_apply,smul_eq_mul]
    have hh := hv.const_mul c
    rw [mul_zero] at hh
    exact ((stretch_cont a).continuousAt.tendsto.comp hh).mul hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (hx (-2)) (hx 2)
    (fun i => test_order (h i).1 f) (fun i => test_order (h i).2 f)

def lengthLimit (ha : a ∈ Ioo (0:ℝ) 2) (ω : Ω) : M := stretch a 0 • radialCircle ha ω

theorem lengthLimit_meas (ha : a ∈ Ioo (0:ℝ) 2) :
    Measurable (fun ω => (lengthLimit ha ω : Measure Boundary)) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  change Measurable (fun ω => (stretch a 0 • (radialCircle ha ω : Measure Boundary)) s)
  simp only [Measure.smul_apply]
  exact measurable_const.smul ((Measure.measurable_coe hs).comp (radialCircle_meas ha))

theorem scaled_nonzero {μ : M} (hμ : μ ≠ 0) {c : ℝ≥0} (hc : 0 < c) : c • μ ≠ 0 := by
  apply (FiniteMeasure.mass_nonzero_iff _).mp
  rw [FiniteMeasure.mass,FiniteMeasure.smul_apply,smul_eq_mul]
  exact mul_ne_zero hc.ne' (μ.mass_nonzero_iff.mpr hμ)

theorem normalized_scaled {μ : M} (hμ : μ ≠ 0) {c : ℝ≥0} (hc : 0 < c) :
    (c • μ).normalize = μ.normalize := by
  have he : (c • μ).normalize.toFiniteMeasure = μ.normalize.toFiniteMeasure := by
    rw [FiniteMeasure.normalize_eq_inv_mass_smul_of_nonzero _ (scaled_nonzero hμ hc),
      FiniteMeasure.normalize_eq_inv_mass_smul_of_nonzero _ hμ,smul_smul]
    rw [FiniteMeasure.mass,FiniteMeasure.smul_apply,smul_eq_mul,mul_inv_rev,
        mul_assoc,inv_mul_cancel₀ hc.ne',mul_one]
    rfl
  exact Subtype.ext (congrArg (fun m : M => (m : Measure Boundary)) he)

theorem normalized_lengthLimit (ha : a ∈ Ioo (0:ℝ) 2) :
    ∀ᵐ ω ∂freeSource, (lengthLimit ha ω).normalize = (Barrier.Shift.circle ha ω.2).normalize := by
  filter_upwards [radial_nonzero ha] with ω h
  exact normalized_scaled h (stretch_pos a 0)

theorem arcLength_weak (ha : a ∈ Ioo (0:ℝ) 2) (ha' : a^2 < 2)
    (hv : ∀ n, 0 < v n) (ht : Tendsto v atTop (𝓝[>] 0)) :
    CriticalLength.InProbability freeSource (fun n => arcLength B a (v n)) (lengthLimit ha) := by
  intro u hu
  obtain ⟨s,hs,h⟩ := full_wick_weak B ha ha' hv ht u hu
  have he := ae_all_iff.mpr (fun n => arcLength_bounds B ha.1 (hv n))
  refine ⟨s,hs,?_⟩
  filter_upwards [he,h] with ω hω hω'
  exact squeeze_weak (((tendsto_nhdsWithin_iff.mp ht).1.comp hu.tendsto_atTop).comp
    hs.tendsto_atTop) hω' (fun i => hω (u (s i)))

/-- The same sample of harmonic coefficients gives the normalized limit.
The positive factor coming from the chart and diagonal variance cancels. -/
theorem normalized_arcLength_weak (ha : a ∈ Ioo (0:ℝ) 2) (ha' : a^2 < 2)
    (hv : ∀ n, 0 < v n) (ht : Tendsto v atTop (𝓝[>] 0)) :
    CriticalLength.InProbability freeSource (fun n ω => (arcLength B a (v n) ω).normalize)
      (fun ω => (Barrier.Shift.circle ha ω.2).normalize) := by
  have hz : ∀ᵐ ω ∂freeSource, lengthLimit ha ω ≠ 0 :=
    (radial_nonzero ha).mono fun ω h => scaled_nonzero h (stretch_pos a 0)
  intro u hu
  obtain ⟨s,hs,h⟩ := coupled_normalize (arcLength_weak B ha ha' hv ht) hz u hu
  refine ⟨s,hs,?_⟩
  filter_upwards [h,normalized_lengthLimit ha] with ω hω he
  rw [← he]
  exact hω

end DiskDet.Semicircle
end
