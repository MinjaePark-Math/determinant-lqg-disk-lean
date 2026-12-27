import DiskDet.DiskFields
import DiskDet.FullFieldProjection

/-! # Bulk errors at the disk cutoff

The variance-`q⁻²` product is transported to standard coordinates. The
projection recovery theorem then gives the almost sure limit and the
exact integrated squared loss of the original partial sums. -/

open Filter MeasureTheory Topology
open scoped ENNReal
namespace DiskDet.Sobolev
open SequenceLaw Readout
noncomputable section

private theorem partial_recovery (B : SmoothBasis) {q : ℝ} (hq : 0 < q) :
    (∀ᵐ x ∂source q, Tendsto (fun n => partialSum (bulk B.e) n x) atTop
      (𝓝 (field id (bulk B.e) x))) ∧
    ∀ n, Integrable (fun x => ‖partialSum (bulk B.e) n x - field id (bulk B.e) x‖^2)
      (source q) ∧
      (∫ x, ‖partialSum (bulk B.e) n x - field id (bulk B.e) x‖^2 ∂source q) =
      (1/q)^2 * ∑' j, ‖bulk B.e (j+n)‖^2 := by
  let v := bulk B.e
  let P := probes B.e B.ortho
  have hv := bulk_summable B.e B.ortho
  have hX : MeasurePreserving (scale q) (source q) (Loops.coordinateLaw 1) := by
    refine ⟨by unfold scale; fun_prop, ?_⟩
    rw [← TwoCharge.standard_source]
    simpa only [div_one] using full_transport_law hq (show (0:ℝ) < 1 by norm_num)
  have hc := FixedBoundary.recover_bulk v hv P.bulk P.bulk_v (show (0:ℝ) < 1 by norm_num)
  rw [TwoCharge.standard_source] at hc
  have hr := TwoCharge.projection_recovery v hv P.bulk P.bulk_v (1/q) hX
    (H := fun _ => 0) (ae_of_all _ fun _ i => map_zero (P.bulk i))
  let G := fun x => (1/q) • field id v (scale q x)
  let U := fun n x => TwoCharge.projectBulk v P.bulk n (G x + 0)
  have hU : ∀ᵐ x ∂source q, ∀ n, U n x = partialSum v n x := by
    filter_upwards [hX.quasiMeasurePreserving.ae hc] with x hx
    have hcoord : FixedBoundary.coefficients P.bulk (G x + 0) = x := by
      funext i
      have hi : P.bulk i (field id v (scale q x)) = q * x i := congrFun hx i
      simp only [FixedBoundary.coefficients, G, add_zero, map_smul, hi, smul_eq_mul,
        ← mul_assoc, div_mul_cancel₀ _ hq.ne', one_mul]
    intro n
    exact congrArg (partialSum v n) hcoord
  have ht : ∀ᵐ x ∂source q, Tendsto (fun n => partialSum v n x) atTop (𝓝 (G x)) := by
    filter_upwards [hr.1, hU] with x hx hux
    exact hx.congr' (Eventually.of_forall hux)
  have hg : ∀ᵐ x ∂source q, field id v x = G x := ht.mono fun _ h => h.limUnder_eq
  constructor
  · filter_upwards [ht,hg] with x hx he
    change Tendsto (fun n => partialSum v n x) atTop (𝓝 (field id v x))
    rw [he]
    exact hx
  · intro n
    have h : (fun x => ‖partialSum v n x - field id v x‖^2) =ᵐ[source q]
        (fun x => ‖U n x - G x‖^2) := by
      filter_upwards [hU,hg] with x hx he
      rw [hx n, he]
    exact ⟨(hr.2.1 n).1.congr h.symm, (integral_congr_ae h).trans (hr.2.1 n).2⟩

theorem bulk_ae (B : SmoothBasis) {q : ℝ} (hq : 0 < q) :
    ∀ᵐ x ∂source q, Tendsto (fun n => partialSum (bulk B.e) n x) atTop
      (𝓝 (field id (bulk B.e) x)) :=
  (partial_recovery B hq).1

theorem bulk_loss (B : SmoothBasis) {q : ℝ} (hq : 0 < q) (n : ℕ) :
    (∫⁻ x, ENNReal.ofReal
      (2 * dist (partialSum (bulk B.e) n x) (field id (bulk B.e) x)^2) ∂source q) =
    ENNReal.ofReal (2 * ((1/q)^2 * ∑' j, ‖bulk B.e (j+n)‖^2)) := by
  obtain ⟨hi, he⟩ := (partial_recovery B hq).2 n
  simp_rw [dist_eq_norm]
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul 2)
    (ae_of_all _ fun _ => by positivity), integral_const_mul, he]

theorem bulk_loss_limit (B : SmoothBasis) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal
      (2 * dist (partialSum (bulk B.e) n x) (field id (bulk B.e) x)^2) ∂source q)
      atTop (𝓝 0) := by
  simp_rw [bulk_loss B hq]
  have ht := ((tendsto_sum_nat_add (fun j => ‖bulk B.e j‖^2)).const_mul
    ((1/q)^2)).const_mul 2
  simpa only [mul_zero, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto _).comp ht

end
end DiskDet.Sobolev
