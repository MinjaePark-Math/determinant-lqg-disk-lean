import DiskDet.SubcriticalCircle

/-! # Controlling all small arcs by one random bound -/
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

open UniformEmbedding ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Barrier

def defect (a b : ℝ) (l n : ℕ) (x : ℕ → ℝ) :=
  (massAt a n x - total a b l n x) + closeMass a b l n x

theorem defect_meas (a b : ℝ) (l n : ℕ) : Measurable (defect a b l n) :=
  ((meas_massAt a n).sub (total_meas a b l n)).add (close_meas a b l n)

theorem defect_mean {a b : ℝ} (ha : 0 < a) (hab : a < b) {l n : ℕ} (hl : l ≤ n) :
    (∫⁻ x, defect a b l n x ∂Pstd) ≤ lossTail a b l + pairTail a b l := by
  have ht := lintegral_mono (μ := Pstd) (total_le a b l n)
  rw [mean_massAt] at ht
  unfold defect
  rw [lintegral_add_right _ (close_meas a b l n)]
  refine add_le_add ?_ (close_mean ha b hl)
  rw [lintegral_sub (total_meas _ _ _ _) (ne_of_lt (ht.trans_lt ENNReal.one_lt_top))
    (ae_of_all _ (total_le a b l n)),mean_massAt,tsub_le_iff_right,add_comm]
  exact total_mean ha hab l n

theorem defect_zero {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : rate a b < 1)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) :
    ∀ᵐ x ∂Pstd, liminf (fun l => liminf (fun i => defect a b l (s i) x) atTop) atTop = 0 := by
  have hm (l) : Measurable (fun x => liminf (fun i => defect a b l (s i) x) atTop) :=
    Measurable.liminf (fun i => defect_meas a b l (s i))
  have he (l) : (∫⁻ x, liminf (fun i => defect a b l (s i) x) atTop ∂Pstd) ≤
      lossTail a b l + pairTail a b l := by
    apply (lintegral_liminf_le (fun i => defect_meas a b l (s i))).trans
    have ht : (fun i => ∫⁻ x, defect a b l (s i) x ∂Pstd) ≤ᶠ[atTop]
        (fun _ => lossTail a b l + pairTail a b l) :=
      (Filter.tendsto_atTop.mp hs l).mono fun _ hi => defect_mean ha hab hi
    simpa using liminf_le_liminf ht
  have hz := (loss_zero hab).add (pair_zero hb)
  rw [add_zero] at hz
  have hv := (lintegral_liminf_le (μ := Pstd) hm).trans
    ((liminf_le_liminf (Eventually.of_forall he)).trans hz.liminf_eq.le)
  exact (lintegral_eq_zero_iff (Measurable.liminf hm)).mp (le_antisymm hv (zero_le _))

theorem near_square (a b : ℝ) (l n : ℕ) (x : ℕ → ℝ) (u : Boundary) :
    let g := (arc u (delta l / 2)).indicator (G a b l n x)
    (∫⁻ z, g z ∂arcLaw) * (∫⁻ z, g z ∂arcLaw) ≤ closeMass a b l n x := by
  let f := (arc u (delta l / 2)).indicator (G a b l n x)
  have hg : Measurable (G a b l n x) := by
    change Measurable (Function.uncurry (G a b l n) ∘ (fun z => (x,z)))
    exact (Gmeas a b l n).comp (measurable_const.prodMk measurable_id)
  have hf : Measurable f := hg.indicator (measurable_arc _ _)
  have he (z y : Boundary) : f z * f y ≤ pairs a b l n x z y := by
    unfold f
    by_cases hz : z ∈ arc u (delta l / 2)
    · by_cases hy : y ∈ arc u (delta l / 2)
      · rw [indicator_of_mem hz,indicator_of_mem hy]
        change ‖z.val-u.val‖ ≤ _ at hz
        change ‖y.val-u.val‖ ≤ _ at hy
        have h : ‖z.val-y.val‖ ≤ delta l := by
          rw [norm_sub_rev] at hy
          linarith [norm_sub_le_norm_sub_add_norm_sub z.val u.val y.val]
        rw [pairs,if_pos h]
      · simp [indicator_of_notMem hy]
    · simp [indicator_of_notMem hz]
  have hpair : (∫⁻ z, f z ∂arcLaw) * (∫⁻ z, f z ∂arcLaw) ≤ closeMass a b l n x := by
    rw [← lintegral_mul_const _ hf]
    apply lintegral_mono
    intro z
    dsimp only
    rw [← lintegral_const_mul _ hf]
    exact lintegral_mono (he z)
  exact hpair

def bump (l : ℕ) (u : Boundary) : BTest :=
  thickenedIndicator (half_pos (delta_pos l)) {u}

theorem bump_le (l : ℕ) (u z : Boundary) : asTest (bump l u) z ≤ 1 :=
  ENNReal.coe_le_one_iff.mpr (thickenedIndicator_le_one _ _ _)

theorem bump_square (a b : ℝ) (l n : ℕ) (x : ℕ → ℝ) (u : Boundary) :
    let v := test a b l n (asTest (bump l u)) x
    v*v ≤ closeMass a b l n x := by
  have h : test a b l n (asTest (bump l u)) x ≤
      ∫⁻ z, (arc u (delta l / 2)).indicator (G a b l n x) z ∂arcLaw := by
    apply lintegral_mono
    intro z
    dsimp only
    by_cases hz : z ∈ arc u (delta l / 2)
    · rw [indicator_of_mem hz]
      exact mul_le_of_le_one_right' (bump_le l u z)
    have hn : z ∉ thickening (delta l/2) ({u} : Set Boundary) := by
      rw [thickening_singleton]
      intro ht
      apply hz
      change ‖z.val-u.val‖ ≤ _
      exact le_of_lt (by simpa [mem_ball,Subtype.dist_eq,dist_eq_norm] using ht)
    rw [indicator_of_notMem hz,asTest,bump,thickenedIndicator_zero _ _ hn]
    simp
  exact (mul_le_mul' h h).trans (near_square a b l n x u)

end Barrier

end Chart
end DiskDet.Sobolev

