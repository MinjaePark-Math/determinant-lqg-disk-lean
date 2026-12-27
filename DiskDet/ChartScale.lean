import DiskDet.ChartBulk

/-! # The two charges in the disk measure

An independent unit Gaussian in each block, scaled by the inverse
charge, gives exactly the manuscript's probability factors.
-/
open MeasureTheory Complex Set Metric Filter InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicKernel

namespace Chart
open SequenceLaw TwoCharge Readout
local notation "Pstd" => Loops.coordinateLaw 1
local instance prob_scale : IsProbabilityMeasure Pstd := by
  unfold Loops.coordinateLaw
  infer_instance

theorem block_scale {q : ℝ} (hq : 0 < q) (v : ℕ → H0) (hv : Summable fun j => ‖v j‖^2) :
    (block v (source q)).toMeasure =
      (block v (source 1)).toMeasure.map (fun u => q⁻¹ • u) := by
  have hqmap : source q = (source 1).map (scale (1/q)) :=
    (full_transport_law (by norm_num) hq).symm
  have hm : Measurable (scale (1/q)) := by unfold scale; fun_prop
  change (source q).map (field id v) = ((source 1).map (field id v)).map _
  rw [hqmap, Measure.map_map (measurable_field _ _) hm,
    Measure.map_map (by fun_prop) (measurable_field _ _),standard_source]
  apply Measure.map_congr
  filter_upwards [Quenched.gaussian_partial_ae v hv] with x hx
  let z := (∑' j, Series.mode (GaussianSeries.coord j) (v j) : Lp H0 2 Pstd) x
  change Tendsto (fun n => partialSum v (id n) x) atTop (𝓝 z) at hx
  have he : field id v x = z := hx.limUnder_eq
  simp only [Function.comp_apply,field_scale id v x hx,he,one_div]

def harmonicConstant (q : ℝ) (s : (ℕ → ℝ) × ℝ) :=
  q⁻¹ • harmonicDistribution s.1 + s.2 • oneImage

theorem measurable_harmonicConstant (q : ℝ) : Measurable (harmonicConstant q) :=
  (measurable_const.smul (measurable_harmonicDistribution.comp measurable_fst)).add
    (measurable_snd.smul measurable_const)

def attachBulk (p : ℝ) (s : H0 × H0) := p⁻¹ • s.1 + s.2

theorem measurable_attachBulk (p : ℝ) : Measurable (attachBulk p) := by
  unfold attachBulk
  fun_prop

def harmonicLaw (q : ℝ) := ((Pstd).prod (constantLaw q)).map (harmonicConstant q)

instance harmonic_sfinite (q : ℝ) : SFinite (harmonicLaw q) := by
  unfold harmonicLaw
  infer_instance

theorem disk_decomposition (B : SmoothBasis) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    diskLaw B p q =
      ((gaussianLaw B.e).toMeasure.prod (harmonicLaw q)).map (attachBulk p) := by
  have he : (block harmonicImage (source 1)).toMeasure = (Pstd).map harmonicDistribution := by
    change (source 1).map (field id harmonicImage) = _
    rw [standard_source]
    exact Measure.map_congr harmonicDistribution_ae.symm
  have ha : Measurable (fun z : H0 × H0 => z.1 + z.2) := by fun_prop
  have hu : Measurable (fun u : H0 => p⁻¹ • u) := by fun_prop
  have hv : Measurable (fun x => q⁻¹ • harmonicDistribution x) :=
    measurable_const.smul measurable_harmonicDistribution
  have hc : Measurable (fun z : H0 × ℝ => z.1 + z.2 • oneImage) := by fun_prop
  rw [diskLaw,liouville,reference,realize_prod,centered,
    ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,
    block_scale hp _ (bulk_summable B.e B.ortho),block_scale hq _ harmonic_summable,he,
    Measure.map_map (by fun_prop) measurable_harmonicDistribution]
  change (((((gaussianLaw B.e).toMeasure.map (fun u => p⁻¹ • u)).prod
    ((Pstd).map (fun x => q⁻¹ • harmonicDistribution x))).map
      (fun z => z.1 + z.2)).prod (constantLaw q)).map (fun z => z.1 + z.2 • oneImage) = _
  rw [Measure.map_prod_map _ _ hu hv,Measure.map_map ha (hu.prodMap hv)]
  have hl := Measure.map_prod_map ((gaussianLaw B.e).toMeasure.prod Pstd) (constantLaw q)
    (ha.comp (hu.prodMap hv)) measurable_id
  rw [Measure.map_id] at hl
  have hr := Measure.map_prod_map (gaussianLaw B.e).toMeasure ((Pstd).prod (constantLaw q))
    measurable_id (measurable_harmonicConstant q)
  rw [Measure.map_id] at hr
  rw [hl, Measure.map_map hc ((ha.comp (hu.prodMap hv)).prodMap measurable_id),
      harmonicLaw, hr, Measure.map_map (measurable_attachBulk p)
        (measurable_id.prodMap (measurable_harmonicConstant q)),
      ← Measure.prodAssoc_prod, Measure.map_map
        ((measurable_attachBulk p).comp (measurable_id.prodMap (measurable_harmonicConstant q)))
        MeasurableEquiv.prodAssoc.measurable]
  congr 1
  funext z
  exact add_assoc _ _ _

end Chart
end DiskDet.Sobolev

