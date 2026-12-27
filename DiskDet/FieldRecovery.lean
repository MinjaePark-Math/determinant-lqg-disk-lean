import DiskDet.Quenched

/-! # Recovering the harmonic remainder from interior tests

The Dirichlet series converges in a complete normed space and is included
continuously in the ambient field space, which may carry a weaker topology.
The dual probes read individual coefficients and vanish on harmonic fields.
-/

open MeasureTheory Filter Topology

namespace DiskDet.FieldRecovery
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- Read the interior coordinates of the observation, sum them in the
Dirichlet series topology, and subtract that field in the ambient topology. -/
def split (v : ℕ → E) (J : E →L[ℝ] F) (probe : ℕ → F →L[ℝ] ℝ) (z : F) : F × E :=
  let g := Readout.field id v fun j => probe j z
  (z - J g, g)

/-- This single Borel reconstruction applies to every input law. -/
theorem measurable_split [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    [IsTopologicalAddGroup F] (v : ℕ → E) (J : E →L[ℝ] F) (probe : ℕ → F →L[ℝ] ℝ) :
    Measurable (split v J probe) := by
  have hg := (Readout.measurable_field id v).comp
    (measurable_pi_lambda (fun z i => probe i z) fun i => (probe i).continuous.measurable)
  exact (measurable_id.sub (J.continuous.measurable.comp hg)).prodMk hg

/-- Biorthogonality on the individual modes identifies all the coefficients of
any norm-convergent series, even with an unknown harmonic field added to it. -/
theorem split_convergent_series (v : ℕ → E) (J : E →L[ℝ] F) (probe : ℕ → F →L[ℝ] ℝ)
    (dual : ∀ i j, probe i (J (v j)) = if i = j then 1 else 0)
    {x : ℕ → ℝ} {g : E} (hg : Tendsto (fun n => Readout.partialSum v n x) atTop (𝓝 g))
    (h : F) (harmonic : ∀ i, probe i h = 0) :
    split v J probe (h + J g) = (h, g) := by
  have coords : (fun i => probe i (h + J g)) = x := by
    funext i
    rw [map_add, harmonic, zero_add]
    have hlim := (probe i).continuous.continuousAt.tendsto.comp
      (J.continuous.continuousAt.tendsto.comp hg)
    apply tendsto_nhds_unique hlim
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (i+1)] with n hn
    simp [Function.comp_def, Readout.partialSum, map_sum, dual, mul_ite,
      Finset.mem_range.mpr (by omega : i < n)]
  have hfield : Readout.field id v x = g := hg.limUnder_eq
  simp only [split, coords, hfield, add_sub_cancel_right]

end

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- The same exceptional set works for every harmonic remainder and every
real scale of the Gaussian interior. The recovered field is the measurable
full-sequence series on the canonical product Gaussian space. -/
theorem gaussian_split_ae (v : ℕ → E) (hv : Summable fun j => ‖v j‖ ^ 2)
    (J : E →L[ℝ] F) (probe : ℕ → F →L[ℝ] ℝ)
    (dual : ∀ i j, probe i (J (v j)) = if i = j then 1 else 0) :
    ∀ᵐ x ∂Loops.coordinateLaw 1, ∀ (h : F), (∀ i, probe i h = 0) → ∀ a : ℝ,
      let g := a • Readout.field id v x
      split v J probe (h + J g) = (h, g) := by
  filter_upwards [Quenched.gaussian_partial_ae v hv] with x hx
  intro h hh a
  have hfield : Readout.field id v x = _ := hx.limUnder_eq
  apply split_convergent_series v J probe dual (x := Readout.scale a x) _ h hh
  rw [hfield]
  simpa only [Readout.partialSum_scale] using hx.const_smul a

end
end DiskDet.FieldRecovery
