import DiskDet.MarkedHaar
import DiskDet.ChartLimit

/-! Sample three independent marks from normalized length and order them
counterclockwise with the first mark fixed. The exceptional diagonal is null
for every finite positive diffuse length measure. -/
open MeasureTheory Complex Set Filter Topology
open scoped ComplexConjugate ENNReal
noncomputable section
namespace DiskDet.MarkedChart
open Sobolev MobiusChart UniformEmbedding
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

def good (w : Marks) : Prop := w.1 ≠ w.2.1 ∧ w.1 ≠ w.2.2 ∧ w.2.1 ≠ w.2.2

theorem good_meas : MeasurableSet {w | good w} :=
  (isClosed_eq continuous_fst (continuous_fst.comp continuous_snd)).measurableSet.compl.inter
    ((isClosed_eq continuous_fst (continuous_snd.comp continuous_snd)).measurableSet.compl.inter
      (isClosed_eq (continuous_fst.comp continuous_snd)
        (continuous_snd.comp continuous_snd)).measurableSet.compl)

def coords (w : Marks) := (w.1.val,w.2.1.val,w.2.2.val)

theorem target_good (q : Triple) : second q ≠ third q := by
  intro e
  have h : (cayley (pole q) (second q)).re < (cayley (pole q) (third q)).re :=
    q.property.2.2.2.2.2
  rw [e] at h
  exact lt_irrefl _ h

open scoped Classical in
def label (q : Triple) (w : Marks) : LabelledTriple :=
  ⟨if good w then coords w else q.val, by
    split
    · rename_i h
      exact ⟨w.1.property,w.2.1.property,w.2.2.property,
        fun e => h.1 (Subtype.ext e),fun e => h.2.1 (Subtype.ext e),
        fun e => h.2.2 (Subtype.ext e)⟩
    · exact ⟨q.property.1,q.property.2.1,q.property.2.2.1,q.property.2.2.2.1,
        q.property.2.2.2.2.1,target_good q⟩⟩

def order (q : Triple) (w : Marks) := sortMarks (label q w)

theorem order_meas (q : Triple) : Measurable (order q) := by
  classical
  have hc : Measurable coords := by unfold coords; fun_prop
  have hl : Measurable (label q) :=
    (Measurable.ite good_meas hc (measurable_const (a := q.val))).subtype_mk
  exact measurable_sortMarks.comp hl

theorem order_eq (q : Triple) {w : Marks} (hw : good w) :
    (order q w).val =
      if (cayley w.1 w.2.1).re < (cayley w.1 w.2.2).re then coords w
      else (w.1.val,w.2.2.val,w.2.1.val) := by
  rw [order,sortMarks_val]
  simp only [label,if_pos hw]
  rfl

def normalized (ν : Measure Boundary) := (ν univ)⁻¹ • ν

def iid (ν : Measure Boundary) :=
  (normalized ν).prod ((normalized ν).prod (normalized ν))

variable (ν : Measure Boundary) [IsFiniteMeasure ν]

theorem prob_normalized (h : ν ≠ 0) : IsProbabilityMeasure (normalized ν) := by
  constructor
  rw [normalized,Measure.smul_apply,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Measure.measure_univ_ne_zero.mpr h) (measure_ne_top _ _)

theorem iid_good [NoAtoms ν] (h : ν ≠ 0) : ∀ᵐ w ∂iid ν, good w := by
  letI := prob_normalized ν h
  letI : NoAtoms (normalized ν) := ⟨fun x => by simp [normalized]⟩
  exact ChartLimit.three_marks_distinct (normalized ν)

theorem recenter_meas (h : H0) (q : Triple) :
    Measurable (fun w => recenter h ν (order q w) q) := by
  have hb := measurable_between.comp (measurable_const (a := q) |>.prodMk (order_meas q))
  exact (Chart.measurable_change.comp (measurable_const.prodMk hb)).prodMk
    ((measurable_length ν).comp hb)

end DiskDet.MarkedChart
