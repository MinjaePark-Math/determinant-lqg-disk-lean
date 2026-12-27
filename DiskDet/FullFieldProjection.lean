import DiskDet.FixedBoundary

/-!
# Almost-sure and mean-square recovery of the bulk (Lemma `lem:projection-recovery`)

The ambient sample space may include an arbitrary dependent harmonic background.
The only requirement on the latter is that all the bulk probes annihilate it.
-/

open Filter MeasureTheory Topology
open scoped InnerProductSpace

namespace DiskDet.TwoCharge
open Readout FixedBoundary
noncomputable section

local notation "Pstd" => Loops.coordinateLaw 1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- The finite observable of the field itself. -/
def projectBulk (v : ℕ → E) (probe : ℕ → E →L[ℝ] ℝ) (n : ℕ) (y : E) :=
  partialSum v n (coefficients probe y)

private theorem tail_integral (v : ℕ → E) (hv : Summable fun j => ‖v j‖^2)
    (a : ℝ) (n : ℕ) :
    Integrable (fun x => ‖a • partialSum v n x - a • field id v x‖^2) Pstd ∧
    (∫ x, ‖a • partialSum v n x - a • field id v x‖^2 ∂Pstd) =
      a^2 * ∑' j, ‖v (j+n)‖^2 := by
  let Z := fun j => Series.mode (GaussianSeries.coord j) (v j)
  let Y : Lp E 2 Pstd := ∑' j, Z j
  let S := ∑ j ∈ Finset.range n, Z j
  let T := a • (Y - S)
  have he : (fun x => ‖a • partialSum v n x - a • field id v x‖^2) =ᵐ[Pstd]
      (fun x => ⟪T x, T x⟫_ℝ) := by
    filter_upwards [Quenched.gaussian_partial_ae v hv, GaussianSeries.partial_ae v n,
      Lp.coeFn_smul a (Y-S), Lp.coeFn_sub Y S] with x hx hs ha he
    have hx' : field id v x = Y x := hx.limUnder_eq
    have hs' : S x = partialSum v n x := hs
    rw [real_inner_self_eq_norm_sq, norm_sub_rev, hx']
    unfold T
    rw [ha, Pi.smul_apply, he, Pi.sub_apply, hs', smul_sub]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) T T).congr he.symm, ?_⟩
  rw [integral_congr_ae he, ← L2.inner_def, real_inner_self_eq_norm_sq]
  have hy : Y = S + ∑' j, Z (j+n) :=
    ((GaussianSeries.gaussian_mode_summable v hv).sum_add_tsum_nat_add n).symm
  unfold T
  rw [hy, add_sub_cancel_left]
  simpa only [Z, sub_zero] using GaussianSeries.gaussian_cutoff_mean_square v hv a 0 n

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

set_option maxHeartbeats 500000 in
/-- For any scale `a` (in the manuscript `a = 1/Q`), projection of the total
field converges almost surely and in mean square to the bulk. We give the exact
mean-square error at each cutoff, including zero. -/
theorem projection_recovery (v : ℕ → E) (hv : Summable fun j => ‖v j‖^2)
    (probe : ℕ → E →L[ℝ] ℝ) (dual : ∀ i j, probe i (v j) = if i = j then 1 else 0)
    (a : ℝ) {X : Ω → TwoCharge.Seq} (hX : MeasurePreserving X μ Pstd)
    {H : Ω → E} (hh : ∀ᵐ z ∂μ, ∀ i, probe i (H z) = 0) :
    let G := fun z => a • field id v (X z)
    let U := fun n z => projectBulk v probe n (G z + H z)
    (∀ᵐ z ∂μ, Tendsto (fun n => U n z) atTop (𝓝 (G z))) ∧
    (∀ n, Integrable (fun z => ‖U n z - G z‖^2) μ ∧
      (∫ z, ‖U n z - G z‖^2 ∂μ) = a^2 * ∑' j, ‖v (j+n)‖^2) ∧
    Tendsto (fun n => ∫ z, ‖U n z - G z‖^2 ∂μ) atTop (𝓝 0) := by
  intro G U
  have hc := recover_bulk v hv probe dual (show (0 : ℝ) < 1 by norm_num)
  rw [standard_source] at hc
  have he : ∀ᵐ z ∂μ, ∀ n, U n z = a • partialSum v n (X z) := by
    filter_upwards [hX.quasiMeasurePreserving.ae hc, hh] with z hz hhZ
    intro n
    have hcoord : coefficients probe (G z + H z) = scale a (X z) := by
      funext i
      have hi : probe i (field id v (X z)) = X z i := congrFun hz i
      simp [coefficients, G, map_add, hhZ, hi, scale]
    exact (congrArg (partialSum v n) hcoord).trans (partialSum_scale v a n (X z))
  have hint (n : ℕ) : Integrable (fun z => ‖U n z - G z‖^2) μ ∧
      (∫ z, ‖U n z - G z‖^2 ∂μ) = a^2 * ∑' j, ‖v (j+n)‖^2 := by
    let f := fun x => ‖a • partialSum v n x - a • field id v x‖^2
    have he' : (fun z => ‖U n z - G z‖^2) =ᵐ[μ] f ∘ X := by
      filter_upwards [he] with z hz
      rw [hz n]
      rfl
    obtain ⟨hi, hval⟩ := tail_integral v hv a n
    refine ⟨(hX.integrable_comp_of_integrable hi).congr he'.symm, ?_⟩
    have hm : AEStronglyMeasurable f (μ.map X) := by rw [hX.map_eq]; exact hi.1
    rw [integral_congr_ae he']
    change (∫ z, f (X z) ∂μ) = _
    rw [← integral_map hX.measurable.aemeasurable hm, hX.map_eq]
    exact hval
  refine ⟨?_, hint, ?_⟩
  · filter_upwards [hX.quasiMeasurePreserving.ae (Quenched.gaussian_partial_ae v hv),
      he] with z hz hz'
    have hx : Tendsto (fun n => partialSum v n (X z)) atTop (𝓝 (field id v (X z))) := by
      rw [show field id v (X z) = _ from hz.limUnder_eq]
      exact hz
    exact (hx.const_smul a).congr' (Eventually.of_forall fun n => (hz' n).symm)
  · simp_rw [fun n => (hint n).2]
    simpa only [mul_zero] using (tendsto_sum_nat_add (fun j => ‖v j‖^2)).const_mul (a^2)

end
end DiskDet.TwoCharge
