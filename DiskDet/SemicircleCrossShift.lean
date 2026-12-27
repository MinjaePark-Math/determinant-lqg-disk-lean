import DiskDet.SemicircleIntensity

/-! # One full semicircle and one radial Wick factor at the same barrier -/
open MeasureTheory Filter Topology Set Real
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Semicircle
open HarmonicMass Sobolev Sobolev.Chart UniformEmbedding Barrier
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 110000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "H" => Lp ℝ 2 Pstd
local notation "Seq" => ℕ → ℝ
local notation "J" => Bool × ℕ
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open HarmonicKernel
open scoped ComplexConjugate
variable {a b x y : ℝ} {u v : ℕ → ℝ}

def crossDrift (a x y r : ℝ) (n : ℕ) (p : J) :=
  let z := along x y p.1
  a/2 * (mixed x r z (R p.2) + K (V p.2 (edge z)) (V n (edge y)))

theorem crossDrift_exact (a x y : ℝ) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (a/2) • response (rayVectors x y) (meanVector x r + radialVector (R n) y) =
      crossDrift a x y r n := by
  funext p
  let z := along x y p.1
  have hz : ‖(R p.2:ℂ) * chart z‖ < 1 := by rw [radial_norm z (Rpos _).le]; exact Rlt _
  have hy : ‖(R n:ℂ) * chart y‖ < 1 := by rw [radial_norm y (Rpos _).le]; exact Rlt _
  rw [Pi.smul_apply,smul_eq_mul,response,inner_add_right,real_inner_comm (meanVector x r) _,
    rayVectors,radialVector,radialVector,meanVector_pair _ _ hr (Rpos _).le (Rlt _)]
  change a/2 * (_ + ⟪pointL2 ((R p.2:ℂ)*chart z),pointL2 ((R n:ℂ)*chart y)⟫_ℝ) = _
  rw [pointL2_inner hz hy,crossDrift]
  simp only [V,radialPoint_eq (Rpos _) (Rlt _)]
  rfl

def crossCheck (a b x y r : ℝ) (l n : ℕ) (ω : Seq) :=
  ENNReal.ofReal (sampleDensity a r (x,ω) * W a n ω (edge y)) *
    checkBoth b l (raySamples x y ω)

def crossPass (a b x y r : ℝ) (l n : ℕ) :=
  ∫⁻ ω, checkBoth b l (raySamples x y ω + crossDrift a x y r n) ∂Pstd

theorem crossCheck_integral (a b x y : ℝ) {r : ℝ} (hr : 0 < r) (l n : ℕ) :
    (∫⁻ ω, crossCheck a b x y r l n ω ∂Pstd) =
      ENNReal.ofReal (exp (a^2/4 * mixed x r y (R n))) * crossPass a b x y r l n := by
  have hy := radial_space y (Rpos n).le (Rlt n)
  have hw : (fun ω => W a n ω (edge y)) =ᵐ[Pstd] wickValue a (radialVector (R n) y) :=
    (radial_density_ae a y (Rpos n) (Rlt n)).symm.trans (wickL2_ae hy _)
  have he := observations_two (rayVectors_mem x y) (mean_mem x hr) hy a (check_meas b l)
  rw [crossDrift_exact a x y hr n] at he
  have hk : ⟪meanVector x r,radialVector (R n) y⟫_ℝ = mixed x r y (R n) :=
    meanVector_pair x y hr (Rpos n).le (Rlt n)
  rw [hk] at he
  refine Eq.trans ?_ (he.trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [raySamples_ae x y,sampleDensity_ae x hr a,hw] with ω h hx hy'
    rw [crossCheck,h,hx,hy']
  · congr 1
    apply lintegral_congr_ae
    filter_upwards [raySamples_ae x y] with ω h
    rw [h]

theorem crossCheck_meas (a b x y : ℝ) {r : ℝ} (hr : 0 < r) (l n : ℕ) :
    Measurable (crossCheck a b x y r l n) := by
  have h : Measurable (fun ω => sampleDensity a r (x,ω)) :=
    (measurable_sampleDensity a hr).comp (measurable_const.prodMk measurable_id)
  exact (h.mul (slice (Wmeas a n) (edge y))).ennreal_ofReal.mul
    ((check_meas b l).comp (raySamples_meas x y))

variable (B : SmoothBasis)

def crossRetained (B : SmoothBasis) (a b x y r : ℝ) (l n : ℕ) :=
  ∫⁻ ω, retained B a b r l (x,ω) * G a b l n ω.2 (edge y) ∂freeSource

theorem cross_factor (a b x y r : ℝ) (l n : ℕ) (ω : FreeSample) :
    retained B a b r l (x,ω) * G a b l n ω.2 (edge y) =
      ENNReal.ofReal (bulkDensity B a r (x,ω.1)) * crossCheck a b x y r l n ω.2 := by
  classical
  have hc : accepted b l (raySamples x y ω.2) ↔
      keep b l ω.2 (edge x) ∧ keep b l ω.2 (edge y) := Iff.rfl
  rw [crossCheck,checkBoth,if_congr hc rfl rfl]
  by_cases hx : keep b l ω.2 (edge x) <;> by_cases hy : keep b l ω.2 (edge y) <;>
    simp [retained,hx,hy,G]
  rw [← ENNReal.ofReal_mul (fullDensity_pos B _ _ _).le,fullDensity,mul_assoc]
  exact ENNReal.ofReal_mul (exp_pos _).le

theorem crossRetained_formula (a b x y : ℝ) {r : ℝ} (hr : 0 < r) (l n : ℕ) :
    crossRetained B a b x y r l n =
      ENNReal.ofReal (exp (a^2/4 * mixed x r y (R n))) * crossPass a b x y r l n := by
  have hm : Measurable (fun ω => ENNReal.ofReal (bulkDensity B a r (x,ω))) :=
    ((bulkDensity_meas B hr a).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hi := Integrable.of_integral_ne_zero ((bulkDensity_mean B x hr a).trans_ne one_ne_zero)
  have h : (∫⁻ ω, ENNReal.ofReal (bulkDensity B a r (x,ω)) ∂Pstd) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (exp_pos _).le),
      bulkDensity_mean B x hr a,ENNReal.ofReal_one]
  simp only [crossRetained,cross_factor,freeSource]
  rw [lintegral_prod_mul hm.aemeasurable (crossCheck_meas a b x y hr l n).aemeasurable,
    h,one_mul,crossCheck_integral a b x y hr l n]

end DiskDet.Semicircle
end
