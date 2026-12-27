import DiskDet.HeatSubtraction

/-! # Averaging the three coefficients of the weighted heat expansion -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral


/-- Integrals of coefficients are over the unit interval of path parameters. -/
def averageCoeff (P : ℝ → Coeff) : Coeff where
  area := ∫ a in Ioc (0:ℝ) 1, (P a).area
  rim := ∫ a in Ioc (0:ℝ) 1, (P a).rim
  value := ∫ a in Ioc (0:ℝ) 1, (P a).value

structure IntegrableCoeff (P : ℝ → Coeff) : Prop where
  area : IntegrableOn (fun a => (P a).area) (Ioc 0 1)
  rim : IntegrableOn (fun a => (P a).rim) (Ioc 0 1)
  value : IntegrableOn (fun a => (P a).value) (Ioc 0 1)

theorem power_integrable {u : ℝ → ℝ} (h : IntegrableOn u (Ioc 0 1)) (b : ℂ) (t : ℝ) :
    IntegrableOn (fun a => powerCut b (u a) t) (Ioc 0 1) :=
  (Complex.ofRealCLM.integrable_comp h).mul_const _

theorem power_average (u : ℝ → ℝ) (b : ℂ) (t : ℝ) :
    (∫ a in Ioc (0:ℝ) 1, powerCut b (u a) t) =
      powerCut b (↑(∫ a in Ioc (0:ℝ) 1, u a)) t := by
  unfold powerCut
  rw [integral_mul_const,integral_complex_ofReal]

variable {P : ℝ → Coeff} (h : IntegrableCoeff P)

include h in
theorem model_integrable (t : ℝ) :
    IntegrableOn (fun a => (P a).model t) (Ioc 0 1) :=
  ((power_integrable h.area (-1) t).add (power_integrable h.rim (-(1/2)) t)).add
    (power_integrable h.value 0 t)

include h in
theorem model_average (t : ℝ) :
    (∫ a in Ioc (0:ℝ) 1, (P a).model t) = (averageCoeff P).model t := by
  have h₁ := power_integrable h.area (-1) t
  have h₂ := power_integrable h.rim (-(1/2)) t
  have h₃ := power_integrable h.value 0 t
  simp only [Coeff.model,averageCoeff]
  rw [← power_average (fun a => (P a).area),← power_average (fun a => (P a).rim),
    ← power_average (fun a => (P a).value),← integral_add h₁ h₂]
  exact integral_add (h₁.add h₂) h₃

end DiskDet.Sobolev.Spectral

