import DiskDet.GaussianBlocks
import DiskDet.LipschitzPath

/-! # The derivative along a quarter turn -/
open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped ENNReal NNReal Topology RealInnerProductSpace symmDiff
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
noncomputable section
namespace DiskDet.GaussianDistance

variable {n : ℕ}

def point (w : Vec n × Vec n) (t : ℝ) := Real.cos t • w.1 + Real.sin t • w.2

def velocity (w : Vec n × Vec n) (t : ℝ) := -Real.sin t • w.1 + Real.cos t • w.2

theorem point_deriv (w : Vec n × Vec n) (t : ℝ) :
    HasDerivAt (point w) (velocity w t) t :=
  ((Real.hasDerivAt_cos t).smul_const w.1).add ((Real.hasDerivAt_sin t).smul_const w.2)

theorem path_lipschitz (w : Vec n × Vec n) :
    LipschitzWith (‖w.1‖₊ + ‖w.2‖₊) (point w) := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun t => (point_deriv w t).differentiableAt)
  intro t
  rw [(point_deriv w t).deriv,← NNReal.coe_le_coe,coe_nnnorm,NNReal.coe_add,coe_nnnorm,coe_nnnorm]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,norm_neg,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one t))
    (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one t))

def slope (f : Vec n → ℝ) (w : Vec n × Vec n) (t : ℝ) :=
  fderiv ℝ f (point w t) (velocity w t)

theorem slope_meas (f : Vec n → ℝ) : Measurable (Function.uncurry (slope f)) := by
  have h : Continuous (fun p : (Vec n × Vec n) × ℝ => point p.1 p.2) := by
    unfold point
    fun_prop
  have g : Continuous (fun p : (Vec n × Vec n) × ℝ => velocity p.1 p.2) := by
    unfold velocity
    fun_prop
  have hc : Continuous (fun p : (Vec n →L[ℝ] ℝ) × Vec n => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact hc.measurable.comp (((measurable_fderiv ℝ f).comp h.measurable).prodMk g.measurable)

theorem slope_eq {f : Vec n → ℝ} (hf : LipschitzWith 1 f) :
    ∀ᵐ w ∂(std n).prod (std n), ∀ᵐ t ∂(volume : Measure ℝ),
      slope f w t = deriv (f ∘ point w) t := by
  have hm : MeasurableSet {p : ℝ × (Vec n × Vec n) | DifferentiableAt ℝ f (point p.2 p.1)} :=
    (measurableSet_of_differentiableAt ℝ f).preimage
      (show Measurable (fun p : ℝ × (Vec n × Vec n) => point p.2 p.1) by unfold point; fun_prop)
  have hh : ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ w ∂(std n).prod (std n),
      DifferentiableAt ℝ f (point w t) := by
    apply ae_of_all
    intro t
    have hd := (std_ac n).ae_le (hf.ae_differentiableAt (μ := volume))
    exact (rotate n t).quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae hd)
  filter_upwards [(Measure.ae_ae_comm (p := fun t w => DifferentiableAt ℝ f (point w t)) hm).mp hh] with w hw
  filter_upwards [hw] with t ht
  exact (ht.hasFDerivAt.comp_hasDerivAt t (point_deriv w t)).deriv.symm

end DiskDet.GaussianDistance

