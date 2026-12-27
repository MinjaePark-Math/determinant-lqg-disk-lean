import DiskDet.DiskAnomaly
import DiskDet.SobolevRecovery
import DiskDet.Rotation

/-! # The fixed-boundary coupling on the Sobolev disk
The source and target use exactly the same joint distribution of the
harmonic function and the boundary record. This file starts after the
independent splitting in Proposition 3.2. -/
open Filter MeasureTheory Topology TopologicalSpace
open scoped ENNReal
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
namespace DiskDet.Sobolev
noncomputable section
open SequenceLaw TwoCharge Readout

variable (B : SmoothBasis)

def spliceField (n : ℕ) (p q : ℝ) (g : H0) :=
  (1/q) • projection B.e n g + (1/p) • (g - projection B.e n g)

theorem measurable_spliceField (n : ℕ) (p q : ℝ) : Measurable (spliceField B n p q) := by
  have hp : Measurable (projection B.e n) := by
    have hm := measurable_coords B.e
    unfold projection partialSum
    fun_prop
  unfold spliceField
  fun_prop

theorem mixed_coupling (n : ℕ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (block (bulk B.e) (mixed n p q)).toMeasure =
      (gaussianLaw B.e).toMeasure.map (spliceField B n p q) := by
  have hh : ∀ᵐ x ∂source 1, coords B.e (field id (bulk B.e) x) = x :=
    FixedBoundary.recover_bulk (bulk B.e) (bulk_summable B.e B.ortho)
      (fun j => coefficient (B.e j)) (probes B.e B.ortho).bulk_v (by norm_num)
  change (mixed n p q).map (field id (bulk B.e)) =
    ((source 1).map (field id (bulk B.e))).map (spliceField B n p q)
  rw [← weighted_sequence hp hq, weighted_splice_law n hp hq,
    Measure.map_map (measurable_field _ _) (measurable_head_scale _ _ _),
    Measure.map_map (measurable_spliceField _ _ _ _) (measurable_field _ _)]
  apply Measure.map_congr
  rw [standard_source] at hh ⊢
  filter_upwards [hh, Quenched.gaussian_partial_ae _ (bulk_summable B.e B.ortho)] with x hx ht
  let z := (∑' j, Series.mode (GaussianSeries.coord j) (bulk B.e j) :
    Lp H0 2 (Loops.coordinateLaw 1)) x
  change Tendsto (fun n => partialSum (bulk B.e) (id n) x) atTop (𝓝 z) at ht
  have he : field id (bulk B.e) x = z := ht.limUnder_eq
  rw [he] at hx
  simp only [Function.comp_apply, spliceField, projection, he, hx,
    field_splice id strictMono_id _ x ht, sub_smul, smul_sub]
  abel

variable {A : Type*} [TopologicalSpace A] [PseudoMetrizableSpace A]
    [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]

def coupledPair (n : ℕ) (p q : ℝ) (z : (H0 × A) × H0) : H0 × A :=
  (z.1.1 + spliceField B n p q z.2,z.1.2)

def perimeterWeight (det : (ℂ → ℝ) → ℝ) (n : ℕ) (p q : ℝ) (z : H0 × A) : ℝ≥0∞ :=
  ENNReal.ofReal ((q/p)^n * det (interiorCut B n (coords B.e z.1)).val ^ (3*(q^2-p^2)))

/-- Proposition 4.1. The harmonic function and boundary record may be
dependent. The independent sample is a standard zero-boundary GFF. -/
theorem fixed_coupling {det : (ℂ → ℝ) → ℝ} (hdet : PolyakovAlvarez det)
    (ρ : ProbabilityMeasure (H0 × A)) (hρ : ∀ᵐ z ∂ρ.toMeasure, WeakHarmonic z.1)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∃ laws : ℕ → ProbabilityMeasure (H0 × A),
      (∀ n, (laws n).toMeasure =
        (FixedBoundary.disk (bulk B.e) ρ (source p)).toMeasure.withDensity
          (perimeterWeight B det n p q)) ∧
      (∀ n, (laws n).toMeasure =
        (ρ.toMeasure.prod (gaussianLaw B.e).toMeasure).map (coupledPair B n p q)) ∧
      (∀ n, (laws n).toMeasure.map Prod.snd = ρ.toMeasure.map Prod.snd) ∧
      Tendsto laws atTop (𝓝 (FixedBoundary.disk (bulk B.e) ρ (source q))) := by
  obtain ⟨laws, hw, hp', ht⟩ := fixed_boundary B.e B.ortho ρ hρ hp hq
  refine ⟨laws, fun n => ?_, fun n => ?_, hp',ht⟩
  · have hw' : perimeterWeight B (A := A) det n p q =
        FixedBoundary.weight (fun j => coefficient (B.e j)) n p q := by
      funext z
      rw [perimeterWeight,hdet.bulk]
      rfl
    rw [hw']
    exact hw n
  · have hann : ∀ᵐ z ∂ρ.toMeasure, ∀ i, coefficient (B.e i) z.1 = 0 := by
      filter_upwards [hρ] with z hz i
      exact (weakHarmonic_iff _).mp hz _
    rw [hw n, FixedBoundary.weighted_disk _ (bulk_summable _ B.ortho) (fun j => coefficient (B.e j))
      (probes _ B.ortho).bulk_v
      _ hann n hp hq,FixedBoundary.disk,ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_prod,mixed_coupling _ n hp hq]
    have he := Measure.map_prod_map ρ.toMeasure (gaussianLaw B.e).toMeasure
      measurable_id (measurable_spliceField B n p q)
    rw [Measure.map_id] at he
    rw [he,Measure.map_map (by fun_prop)
      (measurable_id.prodMap (measurable_spliceField B n p q))]
    rfl

end
end DiskDet.Sobolev
