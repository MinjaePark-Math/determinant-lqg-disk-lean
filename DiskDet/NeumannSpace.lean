import DiskDet.MomentStep
import DiskDet.WeakCurl
import DiskDet.HarmonicEnergy

open MeasureTheory Metric Complex Set
open scoped RealInnerProductSpace ComplexConjugate ContDiff
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000

noncomputable section
namespace DiskDet.Sobolev.Neumann

open InnerProductSpace HarmonicMass
open scoped InnerProductSpace

/-! # Finite energy on the unit disk modulo constants

Use the closed real span of the gradients of smooth data on the closed disk.
The gradient itself forgets the additive constant. The two real components
of the complex inner product give the energy and the weak curl test.
-/

theorem grad_cont {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) : Continuous (gradient f) :=
  (toDual ℝ ℂ).symm.continuous.comp (hf.continuous_fderiv (by simp))

theorem grad_disk_mem {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) :
    MemLp (D.indicator (gradient f)) 2 volume :=
  (memLp_indicator_iff_restrict measurableSet_ball).mpr (disk_mem (grad_cont hf))

def diskGrad (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) : Grad := (grad_disk_mem hf).toLp _

theorem diskGrad_ae {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) :
    (diskGrad f hf : ℂ → ℂ) =ᵐ[volume] D.indicator (gradient f) :=
  (grad_disk_mem hf).coeFn_toLp

theorem diskGrad_test (t : Test) : diskGrad t.val (smooth t) = gradients t := by
  apply Lp.ext
  filter_upwards [diskGrad_ae (smooth t), (grad_mem t).coeFn_toLp] with z hz ht
  change diskGrad t.val (smooth t) z = (grad_mem t).toLp _ z
  rw [ht,hz]
  by_cases h : z ∈ D
  · exact indicator_of_mem h _
  · rw [indicator_of_notMem h, gradient, fderiv_of_notMem_tsupport ℝ
      (fun hn => h (inside t hn)), map_zero]

theorem grad_inner (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) (g : Grad) :
    ⟪diskGrad f hf,g⟫_ℂ = ∫ z in D, g z * conj (gradient f z) := by
  rw [L2.inner_def, ← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [diskGrad_ae hf] with z hz
  rw [hz, RCLike.inner_apply]
  by_cases h : z ∈ D <;> simp [h]

theorem grad_inner_re (u g : Grad) : (⟪u,g⟫_ℂ).re = ⟪u,g⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  have he := integral_re ((Lp.memLp g).integrable_mul (Lp.memLp u).star)
  simp only [RCLike.re_to_complex, Pi.mul_apply, Pi.star_apply] at he
  simp only [RCLike.inner_apply, starRingEnd_apply]
  rw [← he]
  apply integral_congr_ae
  filter_upwards with z
  simp [Complex.mul_re, mul_comm]

def dataSet : Set Grad := {g | ∃ (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f), g = diskGrad f hf}

def energySpace : Submodule ℝ Grad := (Submodule.span ℝ dataSet).topologicalClosure

theorem smooth_mem {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) : diskGrad f hf ∈ energySpace :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (show diskGrad f hf ∈ dataSet
    from ⟨f,hf,rfl⟩))

theorem bulk_le : G₀.topologicalClosure ≤ energySpace := by
  apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
  rintro _ ⟨t,rfl⟩
  change factor • gradients t ∈ energySpace
  rw [← diskGrad_test]
  exact energySpace.smul_mem _ (smooth_mem _)

def modeGrad (j : ℕ) : Grad := diskGrad (mode j) (HarmonicMoments.harmonic_smooth j)

def combined : Submodule ℝ Grad :=
  (G₀ ⊔ Submodule.span ℝ (range modeGrad)).topologicalClosure

theorem combined_le : combined ≤ energySpace := by
  apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
  apply sup_le (G₀.le_topologicalClosure.trans bulk_le)
  rw [Submodule.span_le]
  rintro _ ⟨j,rfl⟩
  exact smooth_mem _

theorem orthogonal_data {v : Grad}
    (h : ∀ f : ℂ → ℝ, ∀ hf : ContDiff ℝ ∞ f, ⟪v,diskGrad f hf⟫_ℝ = 0) :
    ∀ u ∈ energySpace, ⟪v,u⟫_ℝ = 0 := by
  let A : Grad →L[ℝ] ℝ := innerSL ℝ v
  have ht : energySpace ≤ LinearMap.ker A.toLinearMap := by
    apply Submodule.topologicalClosure_minimal _ _ (show IsClosed {u : Grad | A u = 0} from
      isClosed_eq A.continuous continuous_const)
    rw [Submodule.span_le]
    rintro _ ⟨f,hf,rfl⟩
    exact h f hf
  exact fun _ hu => ht hu

theorem curl_mem (g : Grad) (hg : g ∈ energySpace) (t : Test) :
    (⟪gradients t,g⟫_ℂ).im = 0 := by
  have he (u : Grad) : ⟪(I : ℂ) • gradients t,u⟫_ℝ = (⟪gradients t,u⟫_ℂ).im := by
    rw [← grad_inner_re, inner_smul_left]
    simp
  rw [← he]
  apply orthogonal_data _ g hg
  intro f hf
  rw [he, ← diskGrad_test, grad_inner]
  convert curl_of_gradient f hf t using 2
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := D) measurableSet_ball,
    ae_restrict_of_ae (diskGrad_ae hf)] with z hz h
  rw [h, indicator_of_mem hz]

end DiskDet.Sobolev.Neumann
