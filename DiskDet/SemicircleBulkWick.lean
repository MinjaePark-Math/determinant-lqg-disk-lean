import DiskDet.SemicircleFullEnergy
import DiskDet.SemicircleSamples

/-! # Wick products from the original zero-boundary coefficients -/
open MeasureTheory ProbabilityTheory Real Topology Filter
open scoped InnerProductSpace NNReal
noncomputable section
namespace DiskDet.Semicircle
open Sobolev
local notation "Pstd" => Loops.coordinateLaw 1
local notation "H" => Lp ℝ 2 Pstd
local notation "Ω" => (ℕ → ℝ)
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw;infer_instance
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 100000

variable (B : SmoothBasis) (x y : ℝ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)

include hr hs in
theorem bulk_convolution :
    (Pstd).map (⇑(bulkVector B x r + bulkVector B y s)) =
      gaussianReal 0 (‖bulkVector B x r + bulkVector B y s‖^2).toNNReal := by
  let v := fun j => traceValue x r (B.e j) + traceValue y s (B.e j)
  have hc : HasSum (fun j => v j ^ 2) (‖bulkVector B x r + bulkVector B y s‖^2) := by
    rw [norm_add_sq_real,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
      bulk_inner B x hr x hr,bulk_inner B y hs y hs,bulk_inner B x hr y hs,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    convert ((coeff_square x hr B).add ((coeff_sum x hr B y hs).mul_left 2)).add
      (coeff_square y hs B) using 1
    funext j
    dsimp only [v]
    ring
  have he : ⇑(bulkVector B x r + bulkVector B y s) =ᵐ[Pstd] Readout.field id v := by
    filter_upwards [bulk_series B x hr,bulk_series B y hs,
      Lp.coeFn_add (bulkVector B x r) (bulkVector B y s)] with ω hx hy h
    rw [h,Pi.add_apply]
    have ht : Tendsto (fun n => ∑ j ∈ Finset.range n, ω j • v j) atTop
        (𝓝 (bulkVector B x r ω + bulkVector B y s ω)) := by
      simp only [v,smul_add,Finset.sum_add_distrib]
      exact hx.add hy
    exact ht.limUnder_eq.symm
  have hi : Summable (fun j => ‖v j‖ ^ 2) := by simpa only [norm_eq_abs,sq_abs] using hc.summable
  rw [Measure.map_congr he]
  have h := FullField.projected_standard v hi (ContinuousLinearMap.id ℝ ℝ)
  change ((Pstd).map (Readout.field id v)).map id =
    gaussianReal 0 ⟨∑' j, v j ^ 2, _⟩ at h
  rw [Measure.map_id] at h
  rw [h]
  congr 1
  exact NNReal.eq (hc.tsum_eq.trans (Real.coe_toNNReal _ (sq_nonneg _)).symm)

theorem wick_gaussian {X : H}
    (hx : (Pstd).map X = gaussianReal 0 (‖X‖^2).toNNReal) (a : ℝ) :
    (∫ ω, wickValue a X ω ∂Pstd) = 1 := by
  simp only [wickValue,Real.exp_sub,integral_div]
  change mgf (⇑X) Pstd (a/2) / _ = _
  rw [mgf_gaussianReal hx,Real.coe_toNNReal _ (sq_nonneg _),
    show 0 * (a/2) + ‖X‖^2 * (a/2)^2 / 2 = a^2/8 * ‖X‖^2 by ring]
  exact div_self (Real.exp_ne_zero _)

def bulkPath (B : SmoothBasis) (r : ℝ) (p : ℝ × Ω) :=
  Readout.field id (fun j => traceValue p.1 r (B.e j)) p.2

def bulkDensity (B : SmoothBasis) (a r : ℝ) (p : ℝ × Ω) :=
  exp (a/2 * bulkPath B r p - a^2/8 * ‖bulkVector B p.1 r‖^2)

theorem bulkPath_meas (r : ℝ) : Measurable (bulkPath B r) := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.limUnder
  intro n
  apply Measurable.stronglyMeasurable
  change Measurable (fun p : ℝ × Ω => ∑ j ∈ Finset.range n, p.2 j • traceValue p.1 r (B.e j))
  apply Finset.measurable_sum
  intro j _
  exact ((measurable_pi_apply j).comp measurable_snd).mul ((trace_meas (B.e j)).comp measurable_fst)

theorem bulk_sq (hr : 0 < r) : ‖bulkVector B x r‖^2 = ‖traceVector x hr‖^2 := by
  rw [← real_inner_self_eq_norm_sq,bulk_inner B x hr x hr,real_inner_self_eq_norm_sq]

include hr in
theorem bulkDensity_meas (a : ℝ) : Measurable (bulkDensity B a r) := by
  have hm : Measurable (fun p : ℝ × Ω => ‖bulkVector B p.1 r‖^2) := by
    have ht := (dirPair_meas hr hr).comp
      (show Measurable (fun p : ℝ × Ω => (p.1,p.1)) from measurable_fst.prodMk measurable_fst)
    simpa only [Function.comp_def,dirPair,real_inner_self_eq_norm_sq,bulk_sq B _ hr] using ht
  exact ((measurable_const.mul (bulkPath_meas B r)).sub (measurable_const.mul hm)).exp

include hr in
theorem bulkDensity_ae (a : ℝ) :
    (fun ω => bulkDensity B a r (x,ω)) =ᵐ[Pstd] wickValue a (bulkVector B x r) := by
  filter_upwards [bulk_ae_readout B x hr] with ω h
  simp only [bulkDensity,bulkPath,wickValue,h]

include hr in
theorem bulkDensity_mean (a : ℝ) :
    (∫ ω, bulkDensity B a r (x,ω) ∂Pstd) = 1 := by
  rw [integral_congr_ae (bulkDensity_ae B x hr a)]
  exact wick_gaussian (by rw [bulk_sq B x hr,bulk_gaussian B x hr]) a

include hr hs in
theorem bulkDensity_pair (a : ℝ) :
    (∫ ω, bulkDensity B a r (x,ω) * bulkDensity B a s (y,ω) ∂Pstd) =
      exponential a (dirPair hr hs) (x,y) := by
  rw [integral_congr_ae (show (fun ω => bulkDensity B a r (x,ω) * bulkDensity B a s (y,ω)) =ᵐ[Pstd]
    (fun ω => wickValue a (bulkVector B x r) ω * wickValue a (bulkVector B y s) ω) from
      (bulkDensity_ae B x hr a).mul (bulkDensity_ae B y hs a)),
    integral_congr_ae (wick_product _ _ _),integral_mul_const,
    wick_gaussian (bulk_convolution B x y hr hs) a,one_mul,bulk_inner B x hr y hs]
  rfl


def fullDensity (B : SmoothBasis) (a r : ℝ) (p : ℝ × FreeSample) :=
  bulkDensity B a r (p.1,p.2.1) * sampleDensity a r (p.1,p.2.2)

include hr in
theorem fullDensity_meas (a : ℝ) : Measurable (fullDensity B a r) :=
  ((bulkDensity_meas B hr a).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
    ((measurable_sampleDensity a hr).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

include hr in
theorem sampleDensity_ae (a : ℝ) :
    (fun ω => sampleDensity a r (x,ω)) =ᵐ[Pstd] wickValue a (meanVector x r) := by
  filter_upwards [sampleMean_ae x hr] with ω he
  simp only [sampleDensity,wickValue,he]

include hr in
theorem fullDensity_ae (a : ℝ) :
    (fun ω => fullDensity B a r (x,ω)) =ᵐ[freeSource]
      (fun ω => exp (a/2 * fullMean B x r ω - a^2/8 * fullVariance x hr)) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (bulkDensity_ae B x hr a),
    Measure.quasiMeasurePreserving_snd.ae (sampleDensity_ae x hr a)] with ω hb hh
  unfold fullDensity
  change bulkDensity B a r (x,ω.1) * sampleDensity a r (x,ω.2) = _
  rw [hb,hh,wickValue,wickValue,← exp_add,bulk_sq B x hr]
  unfold fullMean bulkMean harmonicMean fullVariance
  congr 1
  ring

include hr hs in
theorem sampleDensity_pair (a : ℝ) :
    (∫ ω, sampleDensity a r (x,ω) * sampleDensity a s (y,ω) ∂Pstd) =
      exponential a (harmonicPair r s) (x,y) := by
  rw [integral_congr_ae (show (fun ω => sampleDensity a r (x,ω) * sampleDensity a s (y,ω)) =ᵐ[Pstd]
    (fun ω => wickValue a (meanVector x r) ω * wickValue a (meanVector y s) ω) from
      (sampleDensity_ae x hr a).mul (sampleDensity_ae y hs a)),
    wick_pair (mean_mem x hr) (mean_mem y hs)]
  rfl

include hr hs in
theorem fullDensity_pair (a : ℝ) :
    (∫ ω, fullDensity B a r (x,ω) * fullDensity B a s (y,ω) ∂freeSource) =
      exponential a (fullPair hr hs) (x,y) := by
  unfold fullDensity freeSource
  simp_rw [fun ω : FreeSample => mul_mul_mul_comm (bulkDensity B a r (x,ω.1))
    (sampleDensity a r (x,ω.2)) (bulkDensity B a s (y,ω.1)) (sampleDensity a s (y,ω.2))]
  rw [integral_prod_mul (fun ω => bulkDensity B a r (x,ω) * bulkDensity B a s (y,ω))
    (fun ω => sampleDensity a r (x,ω) * sampleDensity a s (y,ω)),
    bulkDensity_pair B x y hr hs,sampleDensity_pair x y hr hs]
  rw [exponential,exponential,exponential,fullPair,mul_add,exp_add]

include hr hs in
theorem mixedDensity_pair (a : ℝ) :
    (∫ ω, fullDensity B a r (x,ω) * sampleDensity a s (y,ω.2) ∂freeSource) =
      exponential a (harmonicPair r s) (x,y) := by
  unfold fullDensity freeSource
  simp only [mul_assoc]
  rw [integral_prod_mul (fun ω => bulkDensity B a r (x,ω))
    (fun ω => sampleDensity a r (x,ω) * sampleDensity a s (y,ω)),
    bulkDensity_mean B x hr,sampleDensity_pair x y hr hs,one_mul]

end DiskDet.Semicircle
end
