import DiskDet.MarkedMobius

/-! The re-embedding acts by the inverse chart on boundary data.
Choosing the change of variables from the target triple to the sampled
triple puts the sampled marks at the target. -/
open MeasureTheory Complex Set Filter Topology
open scoped ComplexConjugate ENNReal
noncomputable section
namespace DiskDet.MarkedChart
open Sobolev MobiusChart UniformEmbedding
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

abbrev Marks := Boundary × Boundary × Boundary

def marks (p : Triple) : Marks :=
  (⟨pole p,p.property.1⟩,⟨second p,p.property.2.1⟩,⟨third p,p.property.2.2.1⟩)

def transport (c : Chart) (m : Marks) : Marks :=
  (c.move m.1,c.move m.2.1,c.move m.2.2)

theorem move_mul (a b : Chart) (w : Boundary) :
    b.move (a.move w) = (a*b).move w := by
  apply Subtype.ext
  change (b⁻¹).act ((a⁻¹).act w) = ((a*b)⁻¹).act w
  rw [mul_inv_rev,Chart.circle_mul]

theorem transport_mul (a b : Chart) (m : Marks) :
    transport b (transport a m) = transport (a*b) m := by
  simp only [transport,move_mul]

theorem move_of_act {b : Chart} {w z : Boundary} (he : b.act z = w.val) :
    b.move w = z := by
  apply Subtype.ext
  change (b⁻¹).act w = z.val
  rw [← he,← Chart.circle_mul,inv_mul_cancel,Chart.act_one]

theorem positions (p q : Triple) :
    transport (between q p) (marks p) = marks q := by
  obtain ⟨h₁,h₂,h₃⟩ := normalize_marks q p
  refine Prod.ext (move_of_act ?_) (Prod.ext (move_of_act ?_) (move_of_act ?_))
  · exact (between_act q p (pole q)).trans h₁
  · exact (between_act q p (second q)).trans h₂
  · exact (between_act q p (third q)).trans h₃

theorem cont_boundary : Continuous (Function.uncurry Chart.move) := by
  apply Continuous.subtype_mk
  exact Chart.cont_act continuous_fst.inv (continuous_subtype_val.comp continuous_snd)
    fun m => m.2.property.le

theorem cont_transport : Continuous (Function.uncurry transport) :=
  (cont_boundary.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
    ((cont_boundary.comp (continuous_fst.prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_snd)))).prodMk
      (cont_boundary.comp (continuous_fst.prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_snd)))))

theorem cont_marks : Continuous marks := by
  unfold marks pole second third
  fun_prop

theorem measurable_between : Measurable (Function.uncurry between) := by
  have hp : Measurable (fun r : Triple × Triple => (between r.1 r.2).u) := by
    simp only [between,shift,scale,gap,MobiusChart.left,pole,second,third,cayley,top]
    fun_prop
  have ha : Measurable (fun r : Triple × Triple => (between r.1 r.2).a) := by
    simp only [between,shift,scale,gap,MobiusChart.left,pole,second,third,cayley,top,bot]
    fun_prop
  have hm : Measurable (fun r : Triple × Triple => Chart.parameters (between r.1 r.2)) :=
    (hp.subtype_mk).prodMk ha.subtype_mk
  exact Chart.paramHomeo.symm.continuous.measurable.comp hm

end DiskDet.MarkedChart
