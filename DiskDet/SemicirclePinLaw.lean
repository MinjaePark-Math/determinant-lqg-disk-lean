import DiskDet.SemicircleProbe
import DiskDet.ChartScale

/-! # Pinning the full free field by its semicircle average
The fluctuation around the disk boundary mean is the original centered field.
Its joint Gaussian law with the subtracted mean determines the shift in the
change of normalization. The deterministic shift is stated here as a
covariance vector. Its identification with the Cayley formula is separate. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped InnerProductSpace NNReal
noncomputable section
namespace DiskDet.Semicircle
open HarmonicMass Sobolev
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "H" => Lp ℝ 2 Pstd
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw;infer_instance

open scoped ENNReal
variable (B : SmoothBasis) (x : ℝ) {r : ℝ}

def diskSample (ω : FreeSample) := freeBulk B ω + freeHarmonic ω
def rebase (x r : ℝ) := covector (bulk B.e) (bulkVector B x r) +
  covector harmonicImage (meanVector x r)

theorem pin_pair (hr : 0 < r) :
    HalfPlane.GaussianPair freeSource (diskSample B) (fun ω => -fullMean B x r ω)
      (rebase B x r) (fullVariance x hr) := by
  intro L
  let A := probeVector (bulk B.e) L
  let D := probeVector harmonicImage L
  let U := bulkVector B x r
  let V := meanVector x r
  refine ⟨‖A‖^2 + ‖D‖^2,?_⟩
  intro t s
  let F := t • A + (-s) • U
  let G := t • D + (-s) • V
  have h₁ : F ∈ firstChaos := firstChaos.add_mem
    (firstChaos.smul_mem t (probe_first _ (bulk_summable B.e B.ortho) L))
    (firstChaos.smul_mem (-s) (series_first (fun j => traceValue x r (B.e j))))
  have h₂ : G ∈ firstChaos := firstChaos.add_mem
    (firstChaos.smul_mem t (probe_first _ harmonic_summable L))
    (firstChaos.smul_mem (-s) (gaussianSpace_first (mean_mem x hr)))
  refine ⟨(‖F‖^2).toNNReal + (‖G‖^2).toNNReal,?_,?_⟩
  · refine Eq.trans ?_ (coupled_gaussian (first_gaussian h₁) (first_gaussian h₂))
    apply Measure.map_congr
    have hp : MeasurePreserving (@Prod.fst (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd :=
      measurePreserving_fst
    have hq : MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd :=
      measurePreserving_snd
    filter_upwards [hp.quasiMeasurePreserving.ae (probe_combo _ (bulk_summable B.e B.ortho) L U t s),
      hq.quasiMeasurePreserving.ae (probe_combo _ harmonic_summable L V t s),
      hq.quasiMeasurePreserving.ae harmonicDistribution_ae] with ω h k e
    change t * L (freeBulk B ω + freeHarmonic ω) + s * -(U ω.1 + V ω.2) =
      F ω.1 + G ω.2
    change F ω.1 = _ at h
    change G ω.2 = _ at k
    rw [h,k,freeHarmonic,e,freeBulk,map_add]
    ring
  · have he : ‖U‖^2 = ‖traceVector x hr‖^2 := by
      rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
      exact bulk_inner B x hr x hr
    rw [NNReal.coe_add,Real.coe_toNNReal _ (sq_nonneg _),Real.coe_toNNReal _ (sq_nonneg _)]
    unfold F G A D
    rw [probe_norm,probe_norm,he,rebase,map_add,fullVariance]
    unfold U V
    ring

theorem scaled_disk_sample {q : ℝ} (hq : 0 < q) :
    freeSource.map (fun ω => q⁻¹ • diskSample B ω) = (centeredLaw B q q).toMeasure := by
  have hm : Measurable (fun y : H0 => q⁻¹ • y) := measurable_const.smul measurable_id
  have ha : Measurable (fun z : H0 × H0 => z.1 + z.2) := measurable_fst.add measurable_snd
  change freeSource.map ((fun y : H0 => q⁻¹ • y) ∘
    (fun ω => freeBulk B ω + freeHarmonic ω)) = _
  rw [← Measure.map_map hm (sum_centeredLaw B).measurable,(sum_centeredLaw B).map_eq]
  simp only [centeredLaw,TwoCharge.centered,ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_prod]
  rw [Chart.block_scale hq _ (bulk_summable B.e B.ortho),Chart.block_scale hq _ harmonic_summable,
    Measure.map_prod_map _ _ hm hm,Measure.map_map ha (hm.prodMap hm),Measure.map_map hm ha]
  congr 1
  funext z
  exact smul_add _ _ _

theorem pin_change {q : ℝ} (hq : 0 < q) (hr : 0 < r) :
    (freeSource.prod (FullField.constantMeasure q)).map (fun z : FreeSample × ℝ =>
      q⁻¹ • (diskSample B z.1 + (-fullMean B x r z.1) • oneImage + z.2 • oneImage) +
        (rebase B x r + (-(fullVariance x hr)/2) • oneImage)) =
      ENNReal.ofReal q • diskLaw B q q := by
  have hm : Measurable (fun ω => -fullMean B x r ω) :=
    (((Lp.stronglyMeasurable (bulkVector B x r)).measurable.comp measurable_fst).add
      ((Lp.stronglyMeasurable (meanVector x r)).measurable.comp measurable_snd)).neg
  exact HalfPlane.liouville_normalization hq (by ring : fullVariance x hr = -2*(-(fullVariance x hr)/2))
    (sum_centeredLaw B).measurable hm (pin_pair B x hr) (bulk B.e) harmonicImage oneImage
    (scaled_disk_sample B hq)


end DiskDet.Semicircle
end
