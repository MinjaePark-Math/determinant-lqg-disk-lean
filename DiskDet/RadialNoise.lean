import DiskDet.RadialCriterion

/-! # The Gaussian coefficient sequence recovered from an unmarked field -/
open MeasureTheory Complex Set Metric Filter InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicKernel

namespace Chart
open HarmonicMass HalfPlane
local notation "Pstd" => Loops.coordinateLaw 1
attribute [local instance] prob_std

variable (c : Chart) {ι : Type} [Fintype ι]

open TwoCharge FixedBoundary
open scoped ENNReal

def noise (B : SmoothBasis) (q : ℝ) (h : H0) (i : ℕ) :=
  q * (probes B.e B.ortho).harmonic i (extractHarmonic B.e h)

theorem measurable_noise (B : SmoothBasis) (q : ℝ) : Measurable (noise B q) :=
  measurable_pi_lambda _ fun i => measurable_const.mul
    (((probes B.e B.ortho).harmonic i).continuous.measurable.comp
      (measurable_extractHarmonic B.e))

theorem noise_samples (B : SmoothBasis) (p : ℝ) {q : ℝ} (hq : 0 < q) :
    ∀ᵐ s ∂samples B q, noise B q (assemble p q s) = s.2.1 := by
  let P := probes B.e B.ortho
  have hr := recover_bulk harmonicImage harmonic_summable P.harmonic P.harmonic_w
    (by norm_num : (0 : ℝ) < 1)
  rw [TwoCharge.standard_source] at hr
  unfold samples
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (good_ae B p),
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae
      ((harmonic_represents.and harmonicDistribution_ae).and hr))] with z hg hh
  have hw := ((hh.1.1.1.weakHarmonic hh.1.1.2.1).smul q⁻¹).add (weakHarmonic_one.smul z.2.2)
  funext i
  change q * P.harmonic i (extractHarmonic B.e
    (p⁻¹ • z.1 + (q⁻¹ • harmonicDistribution z.2.1 + z.2.2 • oneImage))) = _
  rw [hg _ hw, map_add,map_smul,map_smul,P.harmonic_c,smul_zero,add_zero,smul_eq_mul,
    mul_inv_cancel_left₀ hq.ne',hh.1.2]
  exact congrFun hh.2 i

theorem noise_law (B : SmoothBasis) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    MeasurePreserving (noise B q) (positive B p q) Pstd := by
  refine ⟨measurable_noise B q,?_⟩
  have he : noise B q ∘ assemble p q =ᵐ[positiveSamples B q] (fun s => s.2.1) :=
    (positive_ac B q).ae_le (noise_samples B p hq)
  rw [← (positive_law B hp hq).map_eq,Measure.map_map (measurable_noise B q)
    (measurable_assemble p q),Measure.map_congr he,(positive_coords B hq).map_eq]

/-- A Borel modification on the null set where the weighted coefficient
sum diverges. Every resulting path is smooth in the open disk. -/
def massSum (x : ℕ → ℝ) := ∑' j, ENNReal.ofReal (x j ^ 2 * ‖planeMode j‖ ^ 2)

theorem measurable_massSum : Measurable massSum := by
  apply Measurable.ennreal_tsum
  intro i
  fun_prop

def clean (x : ℕ → ℝ) := if massSum x < ⊤ then x else 0

theorem measurable_clean : Measurable clean :=
  Measurable.ite (measurableSet_lt measurable_massSum measurable_const) measurable_id measurable_const

theorem clean_weight (x : ℕ → ℝ) :
    Summable (fun j => clean x j ^ 2 * ‖planeMode j‖ ^ 2) := by
  unfold clean
  split
  next h =>
    have he := ENNReal.summable_toReal h.ne
    simpa only [ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) (sq_nonneg _))] using he
  next => simp; exact summable_zero

theorem clean_ae : ∀ᵐ x ∂Pstd, clean x = x := by
  filter_upwards [weighted_ae] with x hx
  have h : massSum x < ⊤ := by
    rw [massSum,← ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg
      (sq_nonneg _) (sq_nonneg _)) hx]
    exact ENNReal.ofReal_lt_top
  exact if_pos h

end Chart
end DiskDet.Sobolev

