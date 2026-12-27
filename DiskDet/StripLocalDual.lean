import DiskDet.StripLocalFunction

/-! Consistent restrictions and evaluation on compactly supported tests. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Strip
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

open Sobolev Metric InnerProductSpace
open scoped RealInnerProductSpace
namespace FunctionField

def vector (f : C(↥D,ℝ)) (n : ℕ) := (localStage n).starProjection (part f n)

theorem test_value (f : C(↥D,ℝ)) {n : ℕ} (t : Test)
    (ht : tsupport t.val ⊆ ball (0:ℂ) (localRadius n)) :
    ⟪into t,vector f n⟫_ℝ = ∫ z, zeroExtend f z * t.val z := by
  exact (Submodule.inner_orthogonalProjection_eq_of_mem_left
    (⟨into t,into_localStage t ht⟩ : localStage n) (part f n)).trans (part_pair f t ht)

theorem compatible (f : C(↥D,ℝ)) : vector f ∈ coherent := by
  intro n m hnm
  refine stage_ext (Submodule.starProjection_apply_mem _ _)
    (Submodule.starProjection_apply_mem _ _) ?_
  intro t ht
  refine (Submodule.inner_orthogonalProjection_eq_of_mem_left
    (⟨into t,into_localStage t ht⟩ : localStage n) (vector f m)).trans ?_
  exact (test_value f t (ht.trans (ball_subset_ball (localRadius_mono.monotone hnm)))).trans
    (test_value f t ht).symm

def toLocal (f : C(↥D,ℝ)) : LocalDual := ⟨vector f,compatible f⟩

theorem toLocal_cont : Continuous toLocal := by
  refine Continuous.subtype_mk ?_ compatible
  exact continuous_pi fun n => (localStage n).starProjection.continuous.comp (part_cont n)

theorem toLocal_read (f : C(↥D,ℝ)) (t : Test) :
    localRead t (toLocal f) = ∫ z in D, zeroExtend f z * t.val z := by
  obtain ⟨n,hn⟩ := local_test_support t
  rw [localRead_eq t _ hn]
  refine (test_value f t hn).trans ?_
  rw [← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  by_cases hz : z ∈ D
  · rw [indicator_of_mem hz]
  rw [indicator_of_notMem hz]
  dsimp only
  rw [zeroExtend,dif_neg hz,zero_mul]

end FunctionField
end DiskDet.TripleAction.Strip
