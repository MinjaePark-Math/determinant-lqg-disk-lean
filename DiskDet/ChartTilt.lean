import DiskDet.ChartGaussian
import DiskDet.CountableObservations
import DiskDet.EnergyKernel

/-! # Cameron–Martin cancellation on all finite disk observations -/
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

def tilted (q : ℝ) := (Pstd).withDensity (tilt q (K c.a c.a) ∘ c.scalar)

theorem shifted_finite (q : ℝ) (z : ι → D) : (c.tilted q).map
    (fun x i => c.recenter x (z i) + q * K (z i) c.a) =
    (Pstd).map (fun x i => pointValue (z i) (harmonicDistribution x)) := by
  have hm : Measurable (fun x i => c.recenter x (z i)) :=
    measurable_pi_lambda _ fun i => c.measurable_recenter (z i)
  refine (cancel_shift (c.finite_pair z) hm c.measurable_scalar q).trans ?_
  refine Eq.trans ?_ (Eq.trans (pullback_law c.hu c.ha (fun i => (z i).val)
    (fun i => mem_ball_zero_iff.mp (z i).property)) ?_)
  · exact Measure.map_congr (c.recenter_ae.mono fun x h => funext fun i => h _)
  · exact Measure.map_congr (harmonic_path_ae.mono fun x h => funext fun i => congrFun h.symm (z i))

def pole : D := ⟨c.a,mem_ball_zero_iff.mpr c.ha⟩

def shift : H0 := Neumann.observation (Neumann.kernel c.pole)

theorem shift_represents : Represents c.shift (fun z => K z c.a) :=
  Neumann.kernel_represents c.pole

theorem kernel_continuous : ContinuousOn (fun z => K z c.a) D := by
  intro z hz
  have hn : 1 - z * conj c.a ≠ 0 := by
    rw [mul_comm]
    exact c.denom (mem_ball_zero_iff.mp hz).le
  exact (continuousAt_const.mul (((continuousAt_const.sub
    (continuousAt_id.mul continuousAt_const)).norm).log (norm_ne_zero_iff.mpr hn))).continuousWithinAt

def centeredPull (x : ℕ → ℝ) := c.dual (harmonicDistribution x) - c.scalar x • oneImage

theorem measurable_centeredPull : Measurable c.centeredPull :=
  (c.dual.continuous.measurable.comp measurable_harmonicDistribution).sub
    (c.measurable_scalar.smul measurable_const)

def corrected (q : ℝ) (x : ℕ → ℝ) := c.centeredPull x + q • c.shift

theorem measurable_corrected (q : ℝ) : Measurable (c.corrected q) :=
  c.measurable_centeredPull.add measurable_const

def transformed (q : ℝ) (x : ℕ → ℝ) (z : ℂ) :=
  field x (c.act z) - c.scalar x + q * K z c.a

theorem test_integrable {f : ℂ → ℝ} (hf : ContinuousOn f D) (t : Test) :
    IntegrableOn (fun z => f z * t.val z) D := by
  have hc : Continuous (fun z => f z * t.val z) := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ D
    · exact (hf.continuousAt (isOpen_ball.mem_nhds hz)).mul (smooth t).continuous.continuousAt
    · apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [(isClosed_tsupport _).isOpen_compl.eventually_mem
        (show z ∉ tsupport t.val from fun h => hz (inside t h))] with y hy
      simp [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport t.val from hy)]
  exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)).mono_set
    ball_subset_closedBall

theorem corrected_path (q : ℝ) : ∀ᵐ x ∂Pstd,
    Represents (c.corrected q x) (c.transformed q x) ∧ ContinuousOn (c.transformed q x) D ∧
    ∀ z : D, c.transformed q x z = c.recenter x z + q * K z c.a := by
  filter_upwards [harmonic_represents,c.scalar_ae,c.recenter_ae] with x hx hs he
  have hc : ContinuousOn (field x ∘ c.act) D := by
    intro z hz
    exact ((hx.2.1 _ (c.interior hz)).1.continuousAt.comp
      (c.regular (mem_ball_zero_iff.mp hz).le).continuousAt).continuousWithinAt
  have hsub := hc.sub (continuousOn_const (c := c.scalar x))
  refine ⟨?_,hsub.add (continuousOn_const.mul c.kernel_continuous),fun z => ?_⟩
  · intro t
    rw [corrected,centeredPull,map_add,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      c.represents_dual hx.1 t,oneImage,read_plane,c.shift_represents t]
    have h₂ := (test_integrable c.kernel_continuous t).const_mul q
    have h₃ := (test_integrable (continuousOn_const (c := (1 : ℝ))) t).const_mul (c.scalar x)
    rw [← integral_const_mul,← integral_const_mul,← integral_sub (test_integrable hc t) h₃]
    have h₄ := (test_integrable hc t).sub h₃
    simp only [Pi.sub_def] at h₄
    rw [← integral_add h₄ h₂]
    apply setIntegral_congr_fun measurableSet_ball
    intro z _
    simp only [transformed,Function.comp_apply]
    ring
  · rw [transformed,he z,hs]
    rfl

end Chart
end DiskDet.Sobolev

