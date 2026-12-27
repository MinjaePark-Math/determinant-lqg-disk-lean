import DiskDet.DiskTorus
import DiskDet.SobolevBasis
import DiskDet.FullFieldSingularity

/-! # The full-field law on the unit disk
We represent H⁻¹ by H₀¹ via its Riesz isometry. All deterministic embedding,
trace and recovery data are constructed here on the disk itself. The measure
used in this file is the cutoff law with the anomaly already evaluated. -/
open Filter MeasureTheory Topology
open scoped InnerProductSpace ENNReal BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
namespace DiskDet.Sobolev
noncomputable section
open TwoCharge SequenceLaw

structure SmoothBasis where
  e : ℕ → Test
  ortho : Orthonormal ℝ (into ∘ e)
  total : (Submodule.span ℝ (Set.range (into ∘ e))).topologicalClosure = ⊤

theorem has_smooth_basis : Nonempty SmoothBasis := by
  obtain ⟨e,he,ht⟩ := exists_smooth_basis
  exact ⟨⟨e,he,ht⟩⟩

variable (B : SmoothBasis)

/-- The law of the disk Weyl field at a positive pair of charges. -/
def diskLaw (p b : ℝ) : Measure H0 := liouville (bulk B.e) harmonicImage oneImage p b

def centeredLaw (q d : ℝ) : ProbabilityMeasure H0 :=
  centered (bulk B.e) harmonicImage (source q) (source d)

def cutoffCentered (n m : ℕ) (p q b d : ℝ) : ProbabilityMeasure H0 :=
  centered (bulk B.e) harmonicImage (mixed n p q) (mixed (2*m) b d)

def coordinates := decode (probes B.e B.ortho)

theorem measurable_coordinates : Measurable (coordinates B) := measurable_decode _

theorem coefficients_law {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    (diskLaw B p b).map (coordinates B) = reference p b :=
  decode_law _ (bulk_summable B.e B.ortho) harmonic_summable hp hb

def finiteTriple (n m : ℕ) (z : ((Fin n → ℝ) × (Fin (2*m) → ℝ)) × ℝ) :
    (H0 × H0) × ℝ :=
  ((∑ i, z.1.1 i • bulk B.e i.val, ∑ j, z.1.2 j • harmonicImage j.val), z.2)

def projections (n m : ℕ) : H0 → (H0 × H0) × ℝ :=
  finiteTriple B n m ∘ (retained n m ∘ coordinates B)

def splitField : H0 → H0 × ℝ :=
  Prod.map (addBlocks (bulk B.e) harmonicImage) id ∘ coordinates B

def evaluatedLaw (n m : ℕ) (p q b d : ℝ) : Measure H0 :=
  weighted (probes B.e B.ortho) n m p q b d

/-- The three conclusions of 1.3 as a property of the unnormalized family
of measures on observations, including equality of actual finite field laws. -/
def Conclusions (q d : ℝ) (P : ℕ → ℕ → Measure H0)
    (L : ℕ → ℕ → ProbabilityMeasure H0) : Prop :=
  (∀ n m, (P n m).map (projections B n m) =
    (diskLaw B q d).map (projections B n m)) ∧
  (∀ n m, (P n m).map (splitField B) = (L n m).toMeasure.prod (constantLaw d)) ∧
  Tendsto (fun i : ℕ × ℕ => L i.1 i.2) atTop (𝓝 (centeredLaw B q d)) ∧
  ∀ F : H0 →ᵇ ℝ, Bornology.IsBounded (Function.support F) →
    Tendsto (fun i : ℕ × ℕ => ∫ y, F y ∂P i.1 i.2) atTop
      (𝓝 (∫ y, F y ∂diskLaw B q d))

/-- A direct disk theorem using only the positive charges and a smooth basis.
The probability laws of the two partially replaced blocks appear explicitly. -/
theorem evaluated_weighting {p q b d : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hb : 0 < b) (hd : 0 < d) :
    Conclusions B q d (fun n m => evaluatedLaw B n m p q b d)
      (fun n m => cutoffCentered B n m p q b d) := by
  have h := determinant_weighting (probes B.e B.ortho) (bulk_summable B.e B.ortho)
    harmonic_summable hp hq hb hd (N := Prod.fst) (M := Prod.snd) (l := atTop)
    (tendsto_atTop.mpr fun n => (eventually_ge_atTop (n, n)).mono fun _ a => a.1)
    (tendsto_atTop.mpr fun n => (eventually_ge_atTop (n, n)).mono fun _ a => a.2)
  refine ⟨fun n m => ?_, h.2⟩
  have hr : Measurable (retained n m ∘ coordinates B) := by
    have h' : Measurable (retained n m) := by unfold retained firstModes; fun_prop
    exact h'.comp (measurable_coordinates B)
  have hf : Measurable (finiteTriple B n m) := by unfold finiteTriple; fun_prop
  rw [projections, ← Measure.map_map hf hr, ← Measure.map_map hf hr]
  exact congrArg (fun μ => Measure.map (finiteTriple B n m) μ) (h.1 n m)

theorem disk_singularity {p q b d : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hb : 0 < b) (hd : 0 < d) (hne : p ≠ q ∨ b ≠ d) :
    (diskLaw B p b).MutuallySingular (diskLaw B q d) :=
  observed_mutuallySingular (probes B.e B.ortho) (bulk_summable B.e B.ortho) harmonic_summable
    hp hq hb hd hne

end
end DiskDet.Sobolev
