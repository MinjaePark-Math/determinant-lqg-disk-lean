import DiskDet.UpperCayley

/-! Test densities on the disk and the upper half-plane, with both Jacobians.
The extensions by zero are smooth, including at the poles of the two charts. -/
open Complex MeasureTheory InnerProductSpace Metric Filter Set
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace DiskDet.Upper
open Sobolev Semicircle
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 110000


structure TestH where
  val : ℂ → ℝ
  regular : ContDiff ℝ ∞ val
  compact : HasCompactSupport val
  inside : tsupport val ⊆ H

open scoped Classical in
def transfer (A : Set ℂ) (F : ℂ → ℂ) (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  if z ∈ A then J F z * u (F z) else 0

variable {A B : Set ℂ} {F G : ℂ → ℂ} {u : ℂ → ℝ}

theorem transfer_support (hi : ∀ z ∈ A, G (F z) = z)
    (hG : ContinuousOn G B) (hc : HasCompactSupport u) (hu : tsupport u ⊆ B) :
    tsupport (transfer A F u) ⊆ G '' tsupport u := by
  apply closure_minimal _ (IsCompact.image_of_continuousOn hc (hG.mono hu)).isClosed
  intro z hz
  by_cases h : z ∈ A
  · refine ⟨F z,subset_tsupport u ?_,hi z h⟩
    intro he
    exact hz (by simp [transfer,h,he])
  exact (hz (by simp [transfer,h])).elim

theorem transfer_smooth (ho : IsOpen A) (hi : ∀ z ∈ A, G (F z) = z)
    (hm : MapsTo G B A) (hF : ∀ z ∈ A, ContDiffAt ℂ ∞ F z)
    (hG : ContinuousOn G B) (hc : HasCompactSupport u) (hu : tsupport u ⊆ B)
    (hs : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (transfer A F u) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ A
  · refine ((smooth_J (hF z hz)).mul
      (hs.contDiffAt.comp z ((hF z hz).restrict_scalars ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [ho.mem_nhds hz] with w hw
    exact if_pos hw
  have hn : z ∉ tsupport (transfer A F u) := by
    intro h
    obtain ⟨w,hw,rfl⟩ := transfer_support hi hG hc hu h
    exact hz (hm (hu hw))
  exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp hn)

theorem cont_f : ContinuousOn f D :=
  fun _ h => (smooth_f h).continuousAt.continuousWithinAt

theorem cont_chart : ContinuousOn chart H :=
  fun _ h => (smooth_chart h).continuousAt.continuousWithinAt

def liftTest (t : Test) : TestH where
  val := transfer H chart t.val
  regular := transfer_smooth open_H (fun _ h => right h) (fun _ h => toHalf h)
    (fun _ h => smooth_chart h) cont_f (compact t) (inside t) (smooth t)
  compact := (IsCompact.image_of_continuousOn (compact t) (cont_f.mono (inside t))).of_isClosed_subset
    (isClosed_tsupport _) (transfer_support (fun _ h => right h) cont_f (compact t) (inside t))
  inside := (transfer_support (fun _ h => right h) cont_f (compact t) (inside t)).trans
    (image_subset_iff.mpr fun _ h => toHalf (inside t h))

def lowerTest (t : TestH) : Test where
  val := transfer D f t.val
  property := ⟨transfer_smooth isOpen_ball (fun _ h => left h) (fun _ h => toDisk h)
    (fun _ h => smooth_f h) cont_chart t.compact t.inside t.regular,
    (transfer_support (fun _ h => left h) cont_chart t.compact t.inside).trans
      (image_subset_iff.mpr fun _ h => toDisk (t.inside h))⟩

theorem lift_eval (t : Test) {w : ℂ} (hw : w ∈ H) :
    (liftTest t).val w = J chart w * t.val (chart w) := if_pos hw

theorem lower_eval (t : TestH) {z : ℂ} (hz : z ∈ D) :
    (lowerTest t).val z = J f z * t.val (f z) := if_pos hz

theorem lower_lift (t : Test) : lowerTest (liftTest t) = t := by
  apply Subtype.ext
  funext z
  by_cases hz : z ∈ D
  · rw [lower_eval _ hz,lift_eval _ (toHalf hz),left hz,← mul_assoc,J_cancel hz,one_mul]
  rw [image_eq_zero_of_notMem_tsupport (fun h => hz (inside _ h)),
    image_eq_zero_of_notMem_tsupport (fun h => hz (inside t h))]

theorem lift_lower (t : TestH) : (liftTest (lowerTest t)).val = t.val := by
  funext w
  by_cases hw : w ∈ H
  · have hc := J_cancel (toDisk hw)
    rw [right hw,mul_comm] at hc
    rw [lift_eval _ hw,lower_eval _ (toDisk hw),right hw,← mul_assoc,hc,one_mul]
  rw [image_eq_zero_of_notMem_tsupport (fun h => hw ((liftTest (lowerTest t)).inside h)),
    image_eq_zero_of_notMem_tsupport (fun h => hw (t.inside h))]

theorem test_integral (g : ℂ → ℝ) (t : Test) :
    (∫ w in H, g w * (liftTest t).val w) = ∫ z in D, g (f z) * t.val z := by
  rw [change_area]
  apply setIntegral_congr_fun measurableSet_ball
  intro z hz
  dsimp only
  rw [lift_eval _ (toHalf hz),left hz]
  linear_combination (g (f z) * t.val z) * J_cancel hz

end DiskDet.Upper
