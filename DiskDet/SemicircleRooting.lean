import DiskDet.SemicircleRayShift

/-! # Two-radius formula for the full retained moment -/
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

variable {r s : ℝ}

theorem harmonicCheck_meas (a b x y : ℝ) (hr : 0 < r) (hs : 0 < s) (l : ℕ) :
    Measurable (harmonicCheck a b x y r s l) := by
  have hm (z t : ℝ) (ht : 0 < t) : Measurable (fun ω => sampleDensity a t (z,ω)) :=
    (measurable_sampleDensity a ht).comp (measurable_const.prodMk measurable_id)
  exact ((hm x r hr).mul (hm y s hs)).ennreal_ofReal.mul
    ((check_meas b l).comp (raySamples_meas x y))

variable (B : SmoothBasis)

def bulkCheck (B : SmoothBasis) (a x y r s : ℝ) (ω : Seq) :=
  ENNReal.ofReal (bulkDensity B a r (x,ω) * bulkDensity B a s (y,ω))

theorem bulkCheck_meas (a x y : ℝ) (hr : 0 < r) (hs : 0 < s) :
    Measurable (bulkCheck B a x y r s) := by
  have hm (z t : ℝ) (ht : 0 < t) : Measurable (fun ω => bulkDensity B a t (z,ω)) :=
    (bulkDensity_meas B ht a).comp (measurable_const.prodMk measurable_id)
  exact ((hm x r hr).mul (hm y s hs)).ennreal_ofReal

theorem bulkCheck_integral (a x y : ℝ) (hr : 0 < r) (hs : 0 < s) :
    (∫⁻ ω, bulkCheck B a x y r s ω ∂Pstd) =
      ENNReal.ofReal (exponential a (dirPair hr hs) (x,y)) := by
  have hi := Integrable.of_integral_ne_zero
    ((bulkDensity_pair B x y hr hs a).trans_ne (exp_ne_zero _))
  have hp (ω : Seq) : 0 ≤ bulkDensity B a r (x,ω) * bulkDensity B a s (y,ω) :=
    (mul_pos (exp_pos _) (exp_pos _)).le
  rw [← bulkDensity_pair B x y hr hs a,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp)]
  rfl

theorem retained_factor (a b x y r s : ℝ) (l : ℕ) (ω : FreeSample) :
    retained B a b r l (x,ω) * retained B a b s l (y,ω) =
      bulkCheck B a x y r s ω.1 * harmonicCheck a b x y r s l ω.2 := by
  classical
  have hc : accepted b l (raySamples x y ω.2) ↔
      keep b l ω.2 (edge x) ∧ keep b l ω.2 (edge y) := Iff.rfl
  rw [harmonicCheck,checkBoth,if_congr hc rfl rfl]
  by_cases hx : keep b l ω.2 (edge x) <;> by_cases hy : keep b l ω.2 (edge y) <;>
    simp [retained,hx,hy]
  rw [← ENNReal.ofReal_mul (fullDensity_pos B _ _ _).le,fullDensity,fullDensity,
    mul_mul_mul_comm,bulkCheck]
  exact ENNReal.ofReal_mul (mul_nonneg (exp_pos _).le (exp_pos _).le)

/-- The only random term remaining after translation is the probability
that the two shifted radial paths pass the barrier at every index. -/
theorem retained_formula (a b x y : ℝ) (hr : 0 < r) (hs : 0 < s) (l : ℕ) :
    retainedKernel B a b r s l (x,y) =
      ENNReal.ofReal (exponential a (fullPair hr hs) (x,y)) * passMass a b x y r s l := by
  simp only [retainedKernel,retained_factor,freeSource]
  rw [lintegral_prod_mul (bulkCheck_meas B a x y hr hs).aemeasurable
    (harmonicCheck_meas a b x y hr hs l).aemeasurable,bulkCheck_integral B a x y hr hs,
    harmonicCheck_integral a b x y hr hs l,← mul_assoc]
  simp only [exponential,fullPair,mul_add,exp_add,ENNReal.ofReal_mul (exp_pos _).le]

end DiskDet.Semicircle
end
