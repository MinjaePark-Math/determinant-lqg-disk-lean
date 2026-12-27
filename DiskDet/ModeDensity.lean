import DiskDet.MultiplierValues
import DiskDet.InsertedHeat

/-! # Probability densities of the Dirichlet modes -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral

open scoped Real RealInnerProductSpace
variable {σ : ℂ → ℝ} {hσ : ContDiff ℝ ∞ σ} (S : System hσ)

/-- Our basis has unit energy. The prefactor converts it to unit mass
for the volume form of the smooth metric. -/
def System.modeDensity (i : ℕ) (z : ℂ) : ℝ :=
  S.eigen i / (2*π) * (weighted hσ (S.basis i) z)^2

theorem System.mode_nonneg (i : ℕ) (z : ℂ) : 0 ≤ S.modeDensity i z := by
  have := S.pos i
  unfold System.modeDensity
  positivity

theorem System.mode_support (i : ℕ) :
    ∀ᵐ z ∂(volume : Measure ℂ), z ∉ D → S.modeDensity i z = 0 := by
  filter_upwards [weighted_values hσ (S.basis i)] with z h
  intro hz
  simp [System.modeDensity,h.1,h.2 hz]

theorem System.mode_mass (i : ℕ) : ∫ z in D, S.modeDensity i z = 1 := by
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero (S.mode_support i)]
  have h := S.weak i (S.basis i)
  rw [real_inner_self_eq_norm_sq,S.basis.orthonormal.1,one_pow,mul_one,L2.inner_def] at h
  simp only [System.modeDensity,integral_const_mul]
  rw [div_mul_eq_mul_div,div_eq_iff (by positivity : 2*π ≠ 0),one_mul, h]
  simp only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

theorem System.mode_integrable (i : ℕ) : IntegrableOn (S.modeDensity i) D :=
  integrable_of_integral_eq_one (S.mode_mass i)

variable {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) {a : ℝ} (T : System (ray hf a))

theorem System.mode_expectation (i : ℕ) :
    ∫ z in D, f z * T.modeDensity i z = T.diagonal hf i := by
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero (by
    filter_upwards [T.mode_support i] with z h
    intro hz
    rw [h hz,mul_zero])]
  have h := T.weak i ((direction hf).op (T.basis i))
  rw [L2.inner_def] at h
  unfold System.diagonal
  apply (mul_right_inj' (by positivity : (2:ℝ)*π ≠ 0)).mp
  rw [h,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [weighted_direction (ray hf a) hf (T.basis i)] with z hz
  rw [hz]
  change 2*π * (f z * (T.eigen i / (2*π) * (weighted (ray hf a) (T.basis i) z)^2)) =
    T.eigen i * (f z * weighted (ray hf a) (T.basis i) z * weighted (ray hf a) (T.basis i) z)
  field_simp

end DiskDet.Sobolev.Spectral

