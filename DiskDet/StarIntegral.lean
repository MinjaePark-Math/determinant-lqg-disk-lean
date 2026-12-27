import DiskDet.StarBound
import DiskDet.StarArc

/-! # Integrate each star by first fixing its center -/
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

namespace Star

variable {m : ℕ}

theorem A_comp {T : Type} [TopologicalSpace T] {f g : T → Boundary} (k : ℕ)
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun u => A k (f u) (g u)) := by
  have h := (cont_A k).comp (hf.prodMk hg)
  simpa only [Function.comp_def,Function.uncurry] using h

theorem star_cont (k n : ℕ) (i : Option (Fin m)) :
    Continuous (fun z : Fin m → Boundary => star k n z i) := by
  cases i with
  | none =>
    exact continuous_finset_sum _ fun j _ => (cont_slice k root).comp (continuous_apply j)
  | some i =>
    apply ((cont_slice k root).comp (continuous_apply i)).add
    unfold rest
    apply continuous_finset_sum
    intro j _
    by_cases h : j = i
    · simp only [if_pos h]
      exact continuous_const
    · simp only [if_neg h]
      exact A_comp n (continuous_apply i) (continuous_apply j)

theorem spokes {t : ℝ} (ht : 0 < t) (m n : ℕ) (y : Boundary) :
    (∫⁻ z, E (t * ∑ j, A n y (z j)) ∂arcs m) ≤ cap t ^ m := by
  simp_rw [Finset.mul_sum]
  rw [exp_product m (continuous_const.mul (cont_slice n y))]
  exact pow_le_pow_left' (arc_cap ht n y) m

theorem variable_star {t : ℝ} (ht : 0 < t) (k n : ℕ) (i : Fin (m+1)) :
    (∫⁻ z, E (t * star k n z (some i)) ∂arcs (m+1)) ≤ cap t ^ (m+1) := by
  let F (p : Boundary × (Fin m → Boundary)) := E (t * A k root p.1) *
    E (t * ∑ j, A n p.1 (p.2 j))
  have hf : Measurable F := by
    apply Measurable.mul
    · exact (E_cont.comp (continuous_const.mul ((cont_slice k root).comp continuous_fst))).measurable
    apply Continuous.measurable
    apply E_cont.comp
    apply continuous_const.mul
    apply continuous_finset_sum
    intro j _
    exact A_comp n continuous_fst ((continuous_apply j).comp continuous_snd)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => Boundary) i
  have he : MeasurePreserving e (arcs (m+1)) (arcLaw.prod (arcs m)) :=
    measurePreserving_piFinSuccAbove (fun _ => arcLaw) i
  have hid (z : Fin (m+1) → Boundary) : E (t * star k n z (some i)) = F (e z) := by
    rw [star,mul_add,E_add,rest,Fin.sum_univ_succAbove _ i]
    simp only [if_true,zero_add,if_neg (Fin.succAbove_ne _ _)]
    rfl
  simp_rw [hid]
  rw [he.lintegral_comp hf,lintegral_prod _ hf.aemeasurable,pow_succ']
  have hx : Measurable (fun y => E (t * A k root y)) :=
    E_cont.measurable.comp (measurable_const.mul (cont_slice k root).measurable)
  apply le_trans _ (mul_le_mul_right' (arc_cap ht k root) (cap t ^ m))
  rw [← lintegral_mul_const _ hx]
  apply lintegral_mono
  intro y
  change (∫⁻ z, E (t * A k root y) * E (t * ∑ j, A n y (z j)) ∂arcs m) ≤ _
  rw [lintegral_const_mul' _ _ (show E (t * A k root y) ≠ ⊤ from ENNReal.ofReal_ne_top)]
  exact mul_le_mul_left' (spokes ht m n y) _

theorem star_integral {t : ℝ} (ht : 0 < t) (k n : ℕ) (i : Option (Fin m)) :
    (∫⁻ z, E (t * star k n z i) ∂arcs m) ≤ cap t ^ m := by
  cases i with
  | none => exact spokes ht m k root
  | some i =>
    cases m with
    | zero => exact Fin.elim0 i
    | succ m => exact variable_star ht k n i

end Star

end Barrier

end Chart
end DiskDet.Sobolev

