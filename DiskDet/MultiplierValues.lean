import DiskDet.MassVariation

/-! # Pointwise representatives of the energy multipliers -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral

theorem multiplier_values (m : Multiplier) (x : H0) :
    ∀ᵐ z ∂(volume : Measure ℂ), toL2 (m.op x) z = m.w z * toL2 x z ∧
      (z ∉ D → toL2 x z = 0) := by
  obtain ⟨v,hv,hl⟩ := mem_closure_iff_seq_limit.mp (dense_into x)
  choose w hw using hv
  have h₁ := (toL2.continuous.tendsto x).comp hl
  have h₂ := (toL2.continuous.tendsto (m.op x)).comp ((m.op.continuous.tendsto x).comp hl)
  obtain ⟨s,hs,he⟩ := (tendstoInMeasure_of_tendsto_Lp h₁).exists_seq_tendsto_ae
  obtain ⟨r,hrm,hr⟩ := (tendstoInMeasure_of_tendsto_Lp
    (h₂.comp hs.tendsto_atTop)).exists_seq_tendsto_ae
  have hv' : ∀ᵐ z ∂(volume : Measure ℂ), ∀ n, toL2 (m.op (v n)) z =
      m.w z * toL2 (v n) z ∧ (z ∉ D → toL2 (v n) z = 0) := by
    refine ae_all_iff.mpr fun n => ?_
    rw [← hw n,Multiplier.op_into,toL2_into,toL2_into]
    filter_upwards [values_ae (m.weight (w n)),values_ae (w n)] with z h k
    rw [h,k]
    exact ⟨rfl,fun hz => image_eq_zero_of_notMem_tsupport (fun ht => hz (inside _ ht))⟩
  filter_upwards [he,hr,hv'] with z h k e
  constructor
  · exact tendsto_nhds_unique k ((tendsto_const_nhds (x := m.w z)).mul
      (h.comp hrm.tendsto_atTop) |>.congr'
        (Eventually.of_forall fun n => (e (s (r n))).1.symm))
  · intro hz
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => ((e (s n)).2 hz).symm))

variable {σ f : ℂ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hf : ContDiff ℝ ∞ f)

theorem weighted_values (x : H0) :
    ∀ᵐ z ∂(volume : Measure ℂ), weighted hσ x z = Real.exp (σ z) * toL2 x z ∧
      (z ∉ D → toL2 x z = 0) :=
  multiplier_values (multiplier hσ) x

theorem weighted_direction (x : H0) :
    ∀ᵐ z ∂(volume : Measure ℂ), weighted hσ ((direction hf).op x) z =
      f z * weighted hσ x z := by
  filter_upwards [weighted_values hσ ((direction hf).op x),weighted_values hσ x,
    multiplier_values (direction hf) x] with z h k e
  rw [h.1,k.1,e.1]
  exact mul_left_comm _ _ _

end DiskDet.Sobolev.Spectral

