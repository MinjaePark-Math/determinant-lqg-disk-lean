import DiskDet.UpperCurl
import DiskDet.UpperApprox

/-! Semicircle-normalized smooth modes in the upper half-plane. The
pairing of gradients is transported without residual boundary terms. -/
open Complex MeasureTheory InnerProductSpace Metric Filter Set
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace DiskDet.Upper
open Sobolev Semicircle
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 110000

open Sobolev.Neumann
open scoped ComplexConjugate InnerProductSpace

theorem lower_support (t : TestH) :
    tsupport (D.indicator (t.val ∘ f)) ⊆ chart '' tsupport t.val := by
  apply closure_minimal _ (IsCompact.image_of_continuousOn t.compact
    (cont_chart.mono t.inside)).isClosed
  intro z hz
  by_cases h : z ∈ D
  · exact ⟨f z,subset_tsupport _ (fun e => hz (by simp [h,e])),left h⟩
  exact (hz (indicator_of_notMem h _)).elim

def lowerScalar (t : TestH) : Test where
  val := D.indicator (t.val ∘ f)
  property := by
    have hs : tsupport (D.indicator (t.val ∘ f)) ⊆ D :=
      (lower_support t).trans (image_subset_iff.mpr fun _ h => toDisk (t.inside h))
    refine ⟨contDiff_iff_contDiffAt.mpr ?_,hs⟩
    intro z
    by_cases h : z ∈ D
    · apply (t.regular.contDiffAt.comp z ((smooth_f h).restrict_scalars ℝ)).congr_of_eventuallyEq
      filter_upwards [isOpen_ball.mem_nhds h] with y hy
      exact indicator_of_mem (s := D) hy (t.val ∘ f)
    exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun e => h (hs e)))

theorem lower_grad (t : TestH) {z : ℂ} (hz : z ∈ D) :
    down (gradient t.val) z = gradient (lowerScalar t).val z := by
  have he : (lowerScalar t).val =ᶠ[𝓝 z] t.val ∘ f := by
    filter_upwards [isOpen_ball.mem_nhds hz] with a ha
    exact indicator_of_mem (s := D) ha (t.val ∘ f)
  rw [down,← grad_comp (t.regular.differentiable (by simp) _) (smooth_f hz)]
  unfold gradient
  rw [he.fderiv_eq]

def normalize (g : ℂ → ℝ) (w : ℂ) :=
  (g ∘ chart) w + -avg 0 1 (g ∘ chart)

theorem normalize_zero {g : ℂ → ℝ} (hg : Good 0 1 (g ∘ chart)) :
    avg 0 1 (normalize g) = 0 := by
  unfold normalize
  rw [avg_add hg (good_const _ _ _),avg_const,add_neg_cancel]

theorem normalize_grad (g : ℂ → ℝ) :
    gradient (normalize g) = gradient (g ∘ chart) := by
  funext w
  unfold gradient normalize
  rw [fderiv_add_const]

variable {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
include hg

theorem normalized_square : square (gradient (normalize g)) := by
  rw [normalize_grad]
  have hm : Measurable (gradient (g ∘ chart)) :=
    (toDual ℝ ℂ).symm.continuous.measurable.comp (measurable_fderiv ℝ (g ∘ chart))
  refine ⟨hm,(down_mem_iff hm).mpr ?_⟩
  have he : D.indicator (down (gradient (g ∘ chart))) = D.indicator (gradient g) := by
    funext z
    by_cases hz : z ∈ D <;> simp [hz]
    exact down_chart hg hz
  rw [← memLp_indicator_iff_restrict measurableSet_ball,he]
  exact grad_disk_mem hg

theorem normalized_rep : rep (normalized_square hg) = diskGrad g hg := by
  apply Lp.ext
  filter_upwards [rep_ae (normalized_square hg),diskGrad_ae hg] with z he hk
  rw [he,hk,normalize_grad]
  by_cases hz : z ∈ D <;> simp [hz]
  exact down_chart hg hz

theorem normalized_curl : irrotational (gradient (normalize g)) := by
  intro t
  rw [normalize_grad,down_pair]
  refine Eq.trans (congrArg Complex.im ?_) (curl_of_gradient g hg (lowerScalar t))
  apply setIntegral_congr_fun measurableSet_ball
  intro z hz
  dsimp only
  rw [down_chart hg hz,lower_grad t hz]

end DiskDet.Upper
