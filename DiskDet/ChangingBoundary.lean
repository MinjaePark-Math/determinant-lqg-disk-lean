import DiskDet.ModeChangeDensity
import DiskDet.DiskRemainder

/-! Section 4, Proposition 4.10 and Theorem 1.8(ii). Finite and limiting
claims are proved from the same two sets of projection and translation data.
The remainder hypotheses use the original, unweighted laws only. -/
open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal
noncomputable section
namespace DiskDet.ModeChange
open Gaussian Translation
variable {Ω Ω' E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {l : Filter ι} {N M : ι → ℕ} {a b : Charges}
    {read : ∀ i, Block (N i) (2*M i) → E}

/-- Data for a disk before any change of law. The map read sums retained
basis modes in the ambient field space. An independent discarded bulk error
and the Parseval comparison are specified in Remainder. -/
structure DiskData (P : Measure Ω) (a : Charges) (X : Ω → E)
    (N M : ι → ℕ) (read : ∀ i, Block (N i) (2*M i) → E) where
  harmonic : ∀ i, Translation P (2*M i)
  gaussian : ∀ i, (harmonic i).p = gaussianDensity a
  cost : ∀ i, Vec (2*M i) → ℝ
  control : ∀ i, (harmonic i).Controlled (cost i)
  bulk : ∀ i, Ω → Vec (N i)
  mBulk : ∀ i, Measurable (bulk i)
  lawBulk : ∀ i, P.map (bulk i) = modes a.q 0
  indep : ∀ i, IndepFun (bulk i) (harmonic i).w P
  B : ℝ
  C : ℝ
  rem : ∀ i, Remainder P (M i) (fun ω => (bulk i ω, (harmonic i).w ω)) X
    (fun ω => read i (bulk i ω, (harmonic i).w ω)) B C

variable {X : Ω → E} {Y : Ω' → E}

def DiskData.project (D : DiskData P a X N M read) (i : ι) (ω : Ω) : Block (N i) (2*M i) :=
  (D.bulk i ω, (D.harmonic i).w ω)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure P] in
theorem DiskData.measurable (D : DiskData P a X N M read) (i : ι) : Measurable (D.project i) :=
  (D.mBulk i).prodMk (D.harmonic i).mw

def ratioAt (D : DiskData P a X N M read) (T : DiskData Q b Y N M read) (ζ : ℂ)
    (i : ι) (z : Block (N i) (2*M i)) : ℝ≥0∞ :=
  ENNReal.ofReal (weight ζ a b (D.harmonic i).correction (T.harmonic i).correction z)

/-- Normalized determinant, mark and perimeter weight applied to the source disk. -/
def tilted (D : DiskData P a X N M read) (T : DiskData Q b Y N M read) (ζ : ℂ)
    (i : ι) : Measure Ω :=
  P.withDensity (Boundary.normalize P (ratioAt D T ζ i ∘ D.project i))

set_option maxHeartbeats 750000 in
/-- The finite and infinite conclusions hold along any prescribed diverging
harmonic cutoff, provided the two unweighted bulk errors tend to zero. In
particular, no tail convergence under the changing law is assumed. -/
theorem change_boundary [l.IsCountablyGenerated] [l.NeBot]
    (D : DiskData P a X N M read) (T : DiskData Q b Y N M read)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (hX : Measurable X) (hY : Measurable Y)
    (hr : ∀ i, Measurable (read i)) (hM : Tendsto M l atTop)
    (hd : Tendsto (fun i => ∫⁻ ω, (D.rem i).bulk ω ∂P) l (𝓝 0))
    (ht : Tendsto (fun i => ∫⁻ ω, (T.rem i).bulk ω ∂Q) l (𝓝 0)) :
    (∀ i, IsProbabilityMeasure (tilted D T ζ i) ∧
      (tilted D T ζ i).map (D.project i) = Q.map (T.project i)) ∧
    ∃ laws : ι → ProbabilityMeasure E,
      (∀ i, (laws i).toMeasure = (tilted D T ζ i).map X) ∧
      Tendsto laws l (𝓝 (ProjectionLimit.asProbability (Q.map Y)
        (Measure.isProbabilityMeasure_map hY.aemeasurable))) := by
  have finite (i) : IsProbabilityMeasure (tilted D T ζ i) ∧
      (tilted D T ζ i).map (D.project i) = Q.map (T.project i) :=
    ((D.harmonic i).transfer (T.harmonic i) hζ a b (D.gaussian i) (T.gaussian i)
      (D.control i) (T.control i) (D.mBulk i) (T.mBulk i) (D.lawBulk i) (T.lawBulk i)
      (D.indep i) (T.indep i)).2.2.2
  letI hp : ∀ i, IsProbabilityMeasure (tilted D T ζ i) := fun i => (finite i).1
  refine ⟨finite, fun i => ProjectionLimit.asProbability ((tilted D T ζ i).map X)
    (Measure.isProbabilityMeasure_map hX.aemeasurable), fun _ => rfl, ?_⟩
  have hu := fun i => (hr i).comp (D.measurable i)
  have hv := fun i => (hr i).comp (T.measurable i)
  apply ProjectionLimit.of_matching (tilted D T ζ) Q hX hY hu hv
  · intro i
    rw [← Measure.map_map (hr i) (D.measurable i), (finite i).2,
      Measure.map_map (hr i) (T.measurable i)]
  · let F := fun i z => ratioAt D T ζ i z / ∫⁻ ω, ratioAt D T ζ i (D.project i ω) ∂P
    have hm (i) : Measurable (F i) :=
      (measurable_weight (N := N i) ζ a b (D.harmonic i).measurable_correction
        (T.harmonic i).measurable_correction).ennreal_ofReal.div measurable_const
    exact remainder_limit (L := D.project) (V := fun i => read i ∘ D.project i)
      (F := F) hM D.rem D.measurable hX hu hd hm hp
  · have hone (i) : Measurable (fun _ : Block (N i) (2*M i) => (1 : ℝ≥0∞)) :=
      measurable_const
    have heq : Q.withDensity (fun _ => 1) = Q := withDensity_one
    have hprob (_i : ι) : IsProbabilityMeasure (Q.withDensity (fun _ => 1)) := by
      rw [heq]
      infer_instance
    simpa only [heq] using
      (remainder_limit (L := T.project) (V := fun i => read i ∘ T.project i)
        (F := fun _ _ => 1) hM T.rem T.measurable hY hv ht hone hprob)

end DiskDet.ModeChange
