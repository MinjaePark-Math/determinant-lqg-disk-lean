import DiskDet.MarkedOrientation

/-! Three iid normalized-length samples commute with re-embedding, including
the permutation that retains the first mark and orders the last two. -/
open MeasureTheory Complex Set Filter Topology
open scoped ComplexConjugate ENNReal
noncomputable section
namespace DiskDet.MarkedChart
open Sobolev MobiusChart UniformEmbedding
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable (c : Chart)

theorem move_ne {x y : Boundary} (h : x ≠ y) : c.move x ≠ c.move y :=
  fun e => act_ne c.inv h (congrArg Subtype.val e)

theorem transport_good {w : Marks} (h : good w) : good (transport c w) :=
  ⟨move_ne c h.1,move_ne c h.2.1,move_ne c h.2.2⟩

theorem sorted_eq (q : Triple) {w : Marks} (hw : good w) :
    marks (order q w) =
      if (cayley w.1 w.2.1).re < (cayley w.1 w.2.2).re then w
      else (w.1,w.2.2,w.2.1) := by
  have he := order_eq q hw
  split <;> rename_i ht
  · rw [if_pos ht] at he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he))
      (Prod.ext (Subtype.ext (congrArg (Prod.fst ∘ Prod.snd) he))
        (Subtype.ext (congrArg (Prod.snd ∘ Prod.snd) he)))
  · rw [if_neg ht] at he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he))
      (Prod.ext (Subtype.ext (congrArg (Prod.fst ∘ Prod.snd) he))
        (Subtype.ext (congrArg (Prod.snd ∘ Prod.snd) he)))

theorem order_move (q : Triple) {w : Marks} (hw : good w) :
    marks (order q (transport c w)) = transport c (marks (order q w)) := by
  rw [sorted_eq q (transport_good c hw),sorted_eq q hw]
  have he : (cayley (transport c w).1 (transport c w).2.1).re <
      (cayley (transport c w).1 (transport c w).2.2).re ↔
      (cayley w.1 w.2.1).re < (cayley w.1 w.2.2).re := preserve c.inv hw.1 hw.2.1
  simp only [he]
  split <;> rfl

theorem normalized_move (ν : Measure Boundary) :
    normalized (ν.map c.move) = (normalized ν).map c.move := by
  rw [normalized,Measure.map_apply c.cont_move.measurable MeasurableSet.univ,
    preimage_univ,normalized,Measure.map_smul]

theorem iid_move (ν : Measure Boundary) [IsFiniteMeasure ν] (h : ν ≠ 0) :
    iid (ν.map c.move) = (iid ν).map (transport c) := by
  letI := prob_normalized ν h
  have hm := c.cont_move.measurable
  rw [iid,normalized_move,Measure.map_prod_map _ _ hm hm,
    Measure.map_prod_map _ _ hm (hm.prodMap hm)]
  rfl

end DiskDet.MarkedChart
