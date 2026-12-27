import DiskDet.StripBands

/-! The radial exponential changes neither the null sets nor the presence
of atoms, regardless of the dependence of the samples across bands. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Strip
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

namespace Radius
variable {S T B : Type*} [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace B]

namespace Bands
variable (b : Bands S T B) (a : ℝ)

theorem piece_equiv (k : ℕ) (x : S × T) :
    b.piece a k x ≪ b.lateral k x.1 ∧ b.lateral k x.1 ≪ b.piece a k x := by
  refine ⟨withDensity_absolutelyContinuous _ _,withDensity_absolutelyContinuous' ?_ ?_⟩
  · exact ((b.density_meas a k).comp measurable_prodMk_left).aemeasurable
  · exact ae_of_all _ (fun _ => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')

theorem same_null (x : S × T) (N : ℕ) (s : Set B) :
    b.tail a N x s = 0 ↔ ∀ k, b.lateral (k+N) x.1 s = 0 := by
  rw [tail,Measure.sum_apply_of_countable, ENNReal.tsum_eq_zero]
  exact forall_congr' fun k =>
    ⟨fun h => (b.piece_equiv a (k+N) x).2 h,fun h => (b.piece_equiv a (k+N) x).1 h⟩

theorem positive {x : S × T} (h : ∃ k, b.lateral k x.1 ≠ 0) : b.tail a 0 x ≠ 0 := by
  intro he
  obtain ⟨k,hk⟩ := h
  have hg : b.tail a 0 x univ = 0 := by rw [he]; rfl
  exact hk (Measure.measure_univ_eq_zero.mp ((b.same_null a x 0 univ).mp hg k))

theorem diffuse {x : S × T} (h : ∀ k, NoAtoms (b.lateral k x.1)) :
    NoAtoms (b.tail a 0 x) := by
  constructor
  intro z
  apply (b.same_null a x 0 {z}).mpr
  intro k
  letI := h (k+0)
  exact measure_singleton z

end Bands
end Radius
end DiskDet.TripleAction.Strip
