import DiskDet.ThreePointReadout
import DiskDet.RecoveredModes
import Mathlib.Probability.Kernel.CondDistrib

/-! # The actual harmonic prefix filtration and its terminal sigma algebra -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
noncomputable section
namespace DiskDet.Sobolev.Change

open ModeChange ModeChange.TranslationTail Chart.Barrier
open Chart.Barrier.Shift
attribute [local instance] boundarySecondCountable boundaryBorel

namespace Forecast

open SequenceLaw RecoveredModes
open scoped ProbabilityTheory

def modes : Filtration ℕ (inferInstance : MeasurableSpace Seq) where
  seq n := MeasurableSpace.comap (firstModes (2*n)) inferInstance
  le' n := measurable_iff_comap_le.mp (measurable_firstModes _)
  mono' := by
    intro n m hnm
    let f := fun (x : Fin (2*m) → ℝ) (i : Fin (2*n)) => x (Fin.castLE (by omega) i)
    have hm : Measurable f := measurable_pi_lambda _ fun _ => measurable_pi_apply _
    have he : firstModes (2*n) = f ∘ firstModes (2*m) := rfl
    dsimp only
    rw [he,← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_iff_comap_le.mp hm)

theorem terminal : (⨆ n, modes n) = (inferInstance : MeasurableSpace Seq) := by
  apply le_antisymm (iSup_le modes.le)
  change (@MeasurableSpace.pi ℕ (fun _ => ℝ) _) ≤ _
  unfold MeasurableSpace.pi
  apply iSup_le
  intro j
  have h : Measurable[modes (j+1)] (firstModes (2*(j+1))) := Measurable.of_comap_le le_rfl
  exact le_trans (measurable_iff_comap_le.mp
    ((measurable_pi_apply (⟨j,by omega⟩ : Fin (2*(j+1)))).comp h)) (le_iSup _ (j+1))

variable (μ : Measure Seq) [IsProbabilityMeasure μ]

def forecast (n : ℕ) : Kernel (Fin (2*n) → ℝ) Seq :=
  condDistrib (id : Seq → Seq) (firstModes (2*n)) μ

instance (n : ℕ) : IsMarkovKernel (forecast μ n) := by
  unfold forecast
  infer_instance

def predictC (c : Seq → ℝ) (n : ℕ) (x : Fin (2*n) → ℝ) :=
  Real.tan (∫ y, Real.arctan (c y) ∂forecast μ n x)

theorem predictC_meas {c : Seq → ℝ} (hc : Measurable c) (n : ℕ) :
    Measurable (predictC μ c n) := by
  have ht : Measurable Real.tan := by
    simp_rw [show Real.tan = fun x => Real.sin x / Real.cos x from funext Real.tan_eq_sin_div_cos]
    exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable
  exact ht.comp (((Real.continuous_arctan.measurable.comp hc).stronglyMeasurable.integral_kernel
    (κ := forecast μ n)).measurable)

theorem predictC_eq {c : Seq → ℝ} (hc : Measurable c) (n : ℕ) :
    predictC μ c n ∘ firstModes (2*n) =ᵐ[μ] constantAt modes μ c n := by
  have hi : Integrable (fun y => Real.arctan (c y)) μ := by
    apply (integrable_const (Real.pi / 2)).mono'
      (Real.continuous_arctan.measurable.comp hc).aestronglyMeasurable
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_le]
      exact ⟨(Real.neg_pi_div_two_lt_arctan _).le,(Real.arctan_lt_pi_div_two _).le⟩
  filter_upwards [condExp_ae_eq_integral_condDistrib_id (measurable_firstModes (2*n)) hi]
    with x hx
  exact congrArg Real.tan hx.symm

theorem predictC_limit {c : Seq → ℝ} (hc : Measurable c) :
    ∀ᵐ x ∂μ, Tendsto (fun n => predictC μ c n (firstModes (2*n) x)) atTop (𝓝 (c x)) := by
  have ht : Measurable[⨆ n, modes n] c := by rw [terminal]; exact hc
  filter_upwards [constant_tendsto modes (μ := μ) ht,ae_all_iff.mpr (predictC_eq μ hc)] with x hx he
  exact hx.congr' (Eventually.of_forall fun n => (he n).symm)

end Forecast

end DiskDet.Sobolev.Change

