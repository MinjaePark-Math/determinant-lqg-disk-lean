import DiskDet.UpperBasis
import DiskDet.UpperGaussian

/-! Lemma B.1 starting from independent standard normal coefficients and
the unit-semicircle-normalized Dirichlet basis of the upper half-plane.
The exceptional set for the series is common to every test. -/
open Complex MeasureTheory InnerProductSpace Metric Filter Set
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace DiskDet.Upper
open Sobolev Semicircle
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 110000

open Sobolev.Neumann
open scoped ComplexConjugate InnerProductSpace

variable (B : SmoothBasis)

def seriesSum (a : FreeSample) (n : ℕ) (w : ℂ) :=
  (∑ i ∈ Finset.range n, a.1 i * basisH B (.inl i) w) +
  (∑ j ∈ Finset.range n, a.2 j * basisH B (.inr j) w)

theorem bulk_val (a : FreeSample) (n : ℕ) (z : ℂ) :
    (bulkTest B a n).val z = ∑ i ∈ Finset.range n, a.1 i * (B.e i).val z := by
  change (tests.subtype (bulkTest B a n)) z = _
  simp only [bulkTest,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rfl

theorem bulk_avg (a : FreeSample) (n : ℕ) :
    avg 0 1 ((bulkTest B a n).val ∘ chart) =
      ∑ i ∈ Finset.range n, a.1 i * avg 0 1 ((B.e i).val ∘ chart) := by
  change traceLinear 0 one_pos (bulkTest B a n) = _
  simp only [bulkTest,map_sum,map_smul,smul_eq_mul]
  rfl

theorem series_eq (a : FreeSample) (n : ℕ) :
    seriesSum B a n = pinned B a n := by
  have he : avg 0 1 (raw B a n) = avg 0 1 ((bulkTest B a n).val ∘ chart) +
      avg 0 1 (HarmonicEnergy.polynomial (Finset.range n) a.2 ∘ chart) :=
    avg_add (trace_good 0 one_pos _) (poly_avg 0 one_pos a.2 (Finset.range n)).1
  funext w
  rw [pinned,he,bulk_avg,(poly_avg 0 one_pos _ _).2]
  simp only [seriesSum,basisH,normalize,diskMode,raw,Function.comp_apply,finiteDisk,bulk_val,
    HarmonicEnergy.polynomial,smul_eq_mul,arcCoeff,mul_add,mul_neg,Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  ring

def seriesField (a : FreeSample) (t : TestH) :=
  limUnder atTop (fun n => ∫ w in H, seriesSum B a n w * t.val w)

theorem series_limit :
    ∀ᵐ a ∂freeSource, ∀ t : TestH, Tendsto
      (fun n => ∫ w in H, seriesSum B a n w * t.val w) atTop (𝓝 (gff B a t)) := by
  simp_rw [series_eq]
  exact pinned_limit B

theorem series_ae : seriesField B =ᵐ[freeSource] gff B := by
  filter_upwards [series_limit B] with a ha
  exact funext fun t => (ha t).limUnder_eq

theorem series_measurable : AEMeasurable (seriesField B) freeSource :=
  (measurable_gff B).aemeasurable.congr (series_ae B).symm

def neumannH := freeSource.map (seriesField B)

theorem neumann_law : neumannH B = upperLaw B := Measure.map_congr (series_ae B)

theorem neumann_independent (C : SmoothBasis) : neumannH B = neumannH C := by
  rw [neumann_law,neumann_law,upper_independent B C]

def LFH (q : ℝ) := ((neumannH B).prod (FullField.constantMeasure q)).map
  (fun p : (TestH → ℝ) × ℝ => phi q p.1 p.2)

/-- Lemma B.1 on all smooth compact test densities. -/
theorem half_plane_normalization {q : ℝ} (hq : 0 < q) :
    (LFH B q).map (pull q) = ENNReal.ofReal q • (diskLaw B q q).map diskReads := by
  rw [LFH,neumann_law]
  exact pull_law B hq

end DiskDet.Upper
