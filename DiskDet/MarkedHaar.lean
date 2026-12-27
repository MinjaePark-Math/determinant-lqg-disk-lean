import DiskDet.MarkedTransport

/-! The left Haar integral is unchanged by passing to the representative
chosen by a labelled triple. This transports the field, the actual boundary
measure and the three marks in a single calculation. -/
open MeasureTheory Complex Set Filter Topology
open scoped ComplexConjugate ENNReal
noncomputable section
namespace DiskDet.MarkedChart
open Sobolev MobiusChart UniformEmbedding
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

abbrev Observation := H0 × Measure Boundary × Marks

def observeAt (h : H0) (ν : Measure Boundary) (m : Marks) (c : Chart) : Observation :=
  (Chart.change h c, ν.map c.move, transport c m)

theorem length_mul (ν : Measure Boundary) (a b : Chart) :
    (ν.map a.move).map b.move = ν.map (a*b).move := by
  rw [Measure.map_map b.cont_move.measurable a.cont_move.measurable]
  exact congrArg (Measure.map · ν) (funext (move_mul a b))

theorem measurable_length (ν : Measure Boundary) [SFinite ν] :
    Measurable (fun c : Chart => ν.map c.move) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have he (c : Chart) : ν.map c.move s = ∫⁻ z, s.indicator (fun _ => (1 : ℝ≥0∞)) (c.move z) ∂ν := by
    rw [← lintegral_map (measurable_const.indicator hs) c.cont_move.measurable,
      lintegral_indicator hs,lintegral_const,Measure.restrict_apply_univ,one_mul]
  simp_rw [he]
  exact ((measurable_const.indicator hs).comp cont_boundary.measurable).lintegral_prod_right'

theorem measurable_observe (h : H0) (ν : Measure Boundary) [SFinite ν] (m : Marks) :
    Measurable (observeAt h ν m) :=
  (Chart.measurable_change.comp (measurable_const.prodMk measurable_id)).prodMk
    ((measurable_length ν).prodMk
      (cont_transport.measurable.comp (measurable_id.prodMk measurable_const)))

def recenter (h : H0) (ν : Measure Boundary) (p q : Triple) :=
  (Chart.change h (between q p),ν.map (between q p).move)

theorem at_recenter (h : H0) (ν : Measure Boundary) (p q : Triple) (c : Chart) :
    observeAt (recenter h ν p q).1 (recenter h ν p q).2 (marks q) c =
    observeAt h ν (marks p) (between q p * c) := by
  simp only [observeAt,recenter,Chart.change_mul,length_mul,← transport_mul,positions]

variable (M : Measure Chart) [M.IsHaarMeasure]

theorem haar_triple (h : H0) (ν : Measure Boundary) [SFinite ν] (p q : Triple)
    {F : Observation → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ c, F (observeAt (recenter h ν p q).1 (recenter h ν p q).2 (marks q) c) ∂M) =
      ∫⁻ c, F (observeAt h ν (marks p) c) ∂M := by
  simp_rw [at_recenter]
  exact (Chart.haar_left M (between q p)).lintegral_comp
    (hF.comp (measurable_observe h ν (marks p)))

end DiskDet.MarkedChart
