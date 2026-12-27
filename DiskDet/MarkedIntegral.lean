import DiskDet.MarkedOrder

/-! The Haar step of Lemma B.2, for the actual Weyl action. First sample
three independent marks in the final chart. Equivalently one may sample in
the original chart, use those marks to select a representative, and only
then average the representative over the group. -/
open MeasureTheory Complex Set Filter Topology
open scoped ComplexConjugate ENNReal
noncomputable section
namespace DiskDet.MarkedChart
open Sobolev MobiusChart UniformEmbedding
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable (h : H0) (ν : Measure Boundary) [IsFiniteMeasure ν] (q : Triple)
  {F : Observation → ℝ≥0∞} (hF : Measurable F)

theorem joint_meas : Measurable (fun z : Chart × Marks =>
    observeAt h ν (marks (order q z.2)) z.1) := by
  have hm : Measurable (fun z : Chart × Marks => marks (order q z.2)) :=
    (cont_marks.measurable.comp (order_meas q)).comp measurable_snd
  exact (Chart.measurable_change.comp (measurable_const.prodMk measurable_fst)).prodMk
    (((measurable_length ν).comp measurable_fst).prodMk
      (cont_transport.measurable.comp (measurable_fst.prodMk hm)))

include hF
variable [NoAtoms ν] (hν : ν ≠ 0)
include hν

theorem sample_move (c : Chart) :
    (∫⁻ w, F (Chart.change h c,ν.map c.move,marks (order q w)) ∂iid (ν.map c.move)) =
      ∫⁻ w, F (observeAt h ν (marks (order q w)) c) ∂iid ν := by
  have hm : Measurable (fun w => F (Chart.change h c,ν.map c.move,marks (order q w))) :=
    hF.comp (measurable_const.prodMk
      (measurable_const.prodMk (cont_marks.measurable.comp (order_meas q))))
  have hc : Measurable (transport c) :=
    cont_transport.measurable.comp (measurable_const.prodMk measurable_id)
  rw [iid_move c ν hν,lintegral_map hm hc]
  apply lintegral_congr_ae
  filter_upwards [iid_good ν hν] with w hw
  rw [order_move c q hw]
  rfl

theorem sample_haar (M : Measure Chart) [M.IsHaarMeasure] :
    (∫⁻ c, ∫⁻ w, F (Chart.change h c,ν.map c.move,marks (order q w))
      ∂iid (ν.map c.move) ∂M) =
    ∫⁻ w, ∫⁻ c, F (observeAt (recenter h ν (order q w) q).1
      (recenter h ν (order q w) q).2 (marks q) c) ∂M ∂iid ν := by
  letI := prob_normalized ν hν
  letI : IsProbabilityMeasure (iid ν) := by unfold iid; infer_instance
  simp_rw [sample_move h ν q hF hν,haar_triple M h ν _ q hF]
  exact lintegral_lintegral_swap (hF.comp (joint_meas h ν q)).aemeasurable

end DiskDet.MarkedChart
