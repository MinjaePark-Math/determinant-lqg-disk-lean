import DiskDet.ChartHarmonic

/-! # The Weyl correction and the scalar coordinate in Proposition 2.3 -/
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

open TwoCharge

def logDerivative := c.shift - (K c.a c.a / 2) • oneImage

theorem logDerivative_represents :
    Represents c.logDerivative (fun z => Real.log ‖deriv c.act z‖) := by
  intro t
  rw [logDerivative,map_sub,map_smul,smul_eq_mul,shift_represents,oneImage,read_plane,
    ← integral_const_mul]
  have h := (test_integrable (continuousOn_const (c := (1 : ℝ))) t).const_mul (K c.a c.a / 2)
  rw [← integral_sub (test_integrable c.kernel_continuous t) h]
  apply setIntegral_congr_fun measurableSet_ball
  intro z hz
  dsimp only [act]
  rw [log_derivative_automorphism c.hu c.ha (mem_ball_zero_iff.mp hz)]
  ring

def weyl (h : H0) := c.dual h + c.logDerivative

theorem measurable_weyl : Measurable c.weyl := c.dual.continuous.measurable.add measurable_const

theorem read_weyl (h : H0) (t : Test) :
    readTest t (c.weyl h) = readTest (c.pushTest t) h +
      ∫ z in D, Real.log ‖deriv c.act z‖ * t.val z := by
  rw [weyl,map_add,c.read_dual,c.logDerivative_represents t]

def newScalar (q : ℝ) (s : (ℕ → ℝ) × ℝ) :=
  (s.1, s.2 - (-c.scalar s.1) / q - K c.a c.a / 2)

theorem measurable_newScalar (q : ℝ) : Measurable (c.newScalar q) := by
  have := c.measurable_scalar
  unfold newScalar
  fun_prop

theorem scalar_change {q : ℝ} (hq : 0 < q) :
    ((Pstd).prod (constantLaw q)).map (c.newScalar q) =
      (c.tilted q).prod (constantLaw q) := by
  have hf : Measurable (HalfPlane.tilt q (K c.a c.a) ∘ c.scalar) := by
    have := c.measurable_scalar
    unfold HalfPlane.tilt
    fun_prop
  ext s hs
  have hg : Measurable (fun x : ℕ → ℝ => constantLaw q (Prod.mk x ⁻¹' s)) :=
    measurable_measure_prodMk_left hs
  rw [Measure.map_apply (c.measurable_newScalar q) hs,
    Measure.prod_apply (c.measurable_newScalar q hs),Measure.prod_apply hs,
    tilted,lintegral_withDensity_eq_lintegral_mul _ hf hg]
  apply lintegral_congr
  intro x
  have he := congrArg (fun ν : Measure ℝ => ν (Prod.mk x ⁻¹' s))
    (translate_constant hq (-c.scalar x) (K c.a c.a))
  dsimp only at he
  rw [Measure.map_apply (by fun_prop) (measurable_prodMk_left hs),
    Measure.smul_apply,smul_eq_mul,neg_mul_neg] at he
  exact he

end Chart
end DiskDet.Sobolev

