import DiskDet.CutoffVariation

/-! # Derivative of the averaged insertion in logarithmic heat time -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral

variable {σ : ℂ → ℝ} {hσ : ContDiff ℝ ∞ σ} (S : System hσ)

theorem System.heatTail_derivative {t : ℝ} (ht : 0 < t) :
    HasDerivAt S.heatTail (-((t:ℂ)⁻¹ * S.heatC t)) t := by
  let g (u : ℝ) := (u:ℂ)⁻¹ * S.heatC u
  have hc (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) : ContinuousAt g x :=
    (Complex.continuous_ofReal.continuousAt.inv₀
      (Complex.ofReal_ne_zero.mpr (show 0 < x from hx).ne')).mul
        (S.heat_continuous.continuousAt (isOpen_Ioi.mem_nhds hx))
  have ht' := half_lt_self ht
  have hi : IntegrableOn g (Ioi (t/2)) := S.heatTail_integrable (half_pos ht)
  have h := intervalIntegral.integral_hasDerivAt_right
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht'.le).mpr
      (hi.mono_set Ioc_subset_Ioi_self))
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi hc t ht) (hc t ht)
  apply (h.const_sub (S.heatTail (t/2))).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht'] with u hu
  have hu' : t/2 < u := hu
  rw [intervalIntegral.integral_of_le hu'.le,eq_sub_iff_add_eq,add_comm]
  have hdis : Disjoint (Ioc (t/2) u) (Ioi u) :=
    disjoint_left.mpr fun _ hx hy => hx.2.not_gt hy
  change (∫ x in Ioc (t/2) u, g x) + (∫ x in Ioi u, g x) = ∫ x in Ioi (t/2), g x
  rw [← setIntegral_union hdis measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
    (hi.mono_set (Ioi_subset_Ioi hu'.le))]
  have hu'' : Ioc (t/2) u ∪ Ioi u = Ioi (t/2) := by
    ext x
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (h|h)
      · exact h.1
      exact hu'.trans h
    · intro hx
      exact (le_or_gt x u).imp (fun h => ⟨hx,h⟩) id
  rw [hu'']

theorem averaged_derivative {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (averagedHeat hf) (((system flat).heatC t - (system hf).heatC t) / (2*t:ℂ)) t := by
  have h := (((system hf).heatTail_derivative ht).sub
    ((system flat).heatTail_derivative ht)).div_const 2
  convert h.congr_of_eventuallyEq (f₁ := averagedHeat hf) (by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    rw [Pi.sub_apply,cutoff_variation hf hu]
    ring) using 1
  ring

end DiskDet.Sobolev.Spectral

