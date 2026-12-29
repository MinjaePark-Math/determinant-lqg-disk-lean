import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-! The two descriptions of the boundary dimension in Section 4.1.
We work with Borel measures on a metric space, so the boundary circle and
arcs in a chart are admissible. We treat the infimum over full-mass carriers
and the measurable statistic read from the masses of shrinking balls. -/

open Set MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace DiskDet.PerimeterDimension

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- Infimum of Hausdorff dimensions of Borel sets of full mass. -/
noncomputable def fullMassDimension (μ : Measure X) : ℝ≥0∞ :=
  ⨅ (s : Set X) (_ : MeasurableSet s) (_ : μ sᶜ = 0), dimH s

theorem dimension_mono_of_ac {μ ν : Measure X} (h : μ ≪ ν) :
    fullMassDimension μ ≤ fullMassDimension ν := by
  refine le_iInf fun s => le_iInf fun hs => le_iInf fun hν => ?_
  exact iInf_le_of_le s (iInf_le_of_le hs (iInf_le _ (h hν)))

/-- Equivalent measures have the same carriers, including after a positive
change of density. -/
theorem dimension_of_equivalent {μ ν : Measure X} (h : μ ≪ ν) (k : ν ≪ μ) :
    fullMassDimension μ = fullMassDimension ν :=
  le_antisymm (dimension_mono_of_ac h) (dimension_mono_of_ac k)

theorem dimension_withDensity (μ : Measure X) {w : X → ℝ≥0∞}
    (hm : Measurable w) (hw : ∀ᵐ x ∂μ, w x ≠ 0) :
    fullMassDimension (μ.withDensity w) = fullMassDimension μ :=
  dimension_of_equivalent (withDensity_absolutelyContinuous μ w)
    (withDensity_absolutelyContinuous' hm.aemeasurable hw)

/-- A countable family of arcs may omit a null set and may overlap.
The full-mass carrier dimension is the supremum of the restricted dimensions. -/
theorem dimension_of_countable_cover (μ : Measure X) (s : ℕ → Set X)
    (hs : ∀ n, MeasurableSet (s n)) (hcov : ∀ᵐ x ∂μ, ∃ n, x ∈ s n) :
    fullMassDimension μ = ⨆ n, fullMassDimension (μ.restrict (s n)) := by
  apply le_antisymm
  · apply le_of_forall_gt
    intro b hb
    obtain ⟨a, ha, hab⟩ := exists_between hb
    have hsmall (n : ℕ) : ∃ t : Set X, MeasurableSet t ∧
        μ.restrict (s n) tᶜ = 0 ∧ dimH t < a := by
      have h := (le_iSup (fun j => fullMassDimension (μ.restrict (s j))) n).trans_lt ha
      simpa only [fullMassDimension, iInf_lt_iff, exists_prop] using h
    choose t ht hnull hdim using hsmall
    have hlocal (n : ℕ) : ∀ᵐ x ∂μ, x ∈ s n → x ∈ t n := by
      apply (ae_restrict_iff' (hs n)).mp
      exact hnull n
    have hfull : μ (⋃ n, t n)ᶜ = 0 := by
      change ∀ᵐ x ∂μ, x ∈ ⋃ n, t n
      filter_upwards [hcov, ae_all_iff.mpr hlocal] with x hx h
      obtain ⟨i, hi⟩ := hx
      exact mem_iUnion.mpr ⟨i, h i hi⟩
    apply lt_of_le_of_lt _ hab
    calc
      fullMassDimension μ ≤ dimH (⋃ n, t n) :=
        iInf_le_of_le _ (iInf_le_of_le (MeasurableSet.iUnion ht) (iInf_le _ hfull))
      _ = ⨆ n, dimH (t n) := dimH_iUnion t
      _ ≤ a := iSup_le fun n => (hdim n).le
  · exact iSup_le fun n => dimension_mono_of_ac Measure.restrict_le_self.absolutelyContinuous

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]

private theorem dimension_map_le (μ : Measure X) (e : X ≃ᵐ Y)
    {K : ℝ≥0} (hf : LipschitzWith K e) :
    fullMassDimension (μ.map e) ≤ fullMassDimension μ := by
  refine le_iInf fun s => le_iInf fun hs => le_iInf fun hnull => ?_
  have him : MeasurableSet (e '' s) := e.measurableEmbedding.measurableSet_image.mpr hs
  have hmass : μ.map e (e '' s)ᶜ = 0 := by
    rw [Measure.map_apply e.measurable him.compl, preimage_compl, e.injective.preimage_image]
    exact hnull
  calc
    fullMassDimension (μ.map e) ≤ dimH (e '' s) :=
      iInf_le_of_le (e '' s) (iInf_le_of_le him (iInf_le _ hmass))
    _ ≤ dimH s := hf.dimH_image_le s

/-- Changing coordinates by a bi-Lipschitz measurable isomorphism preserves
the boundary carrier dimension. -/
theorem dimension_map_biLipschitz (μ : Measure X) (e : X ≃ᵐ Y) {K L : ℝ≥0}
    (hf : LipschitzWith K e) (hg : LipschitzWith L e.symm) :
    fullMassDimension (μ.map e) = fullMassDimension μ := by
  apply le_antisymm (dimension_map_le μ e hf)
  simpa only [e.map_symm_map] using dimension_map_le (μ.map e) e.symm hg

variable [BorelSpace X] [SecondCountableTopology X]

private def perimeterKernel : Kernel (ProbabilityMeasure X) X :=
  ⟨fun μ => μ.toMeasure, measurable_subtype_coe⟩

private instance : IsMarkovKernel (perimeterKernel (X := X)) :=
  ⟨fun μ => μ.property⟩

private def pointedKernel : Kernel (ProbabilityMeasure X × X) X :=
  ⟨fun p => p.1.toMeasure, measurable_subtype_coe.comp measurable_fst⟩

private instance : IsMarkovKernel (pointedKernel (X := X)) :=
  ⟨fun p => p.1.property⟩

/-- The mass of an open ball is jointly measurable in the perimeter and centre. -/
theorem measurable_ballMass (r : ℝ) :
    Measurable (fun p : ProbabilityMeasure X × X => p.1.toMeasure (Metric.ball p.2 r)) := by
  exact Kernel.measurable_kernel_prodMk_left (κ := pointedKernel)
    (t := {p : (ProbabilityMeasure X × X) × X | dist p.2 p.1.2 < r})
    (measurableSet_lt (measurable_snd.dist measurable_fst.snd) measurable_const)

/-- The lower local exponent along radii 2⁻⁽ⁿ⁺¹⁾. An empty ball has
infinite exponent, corresponding to minus the logarithm of zero. -/
noncomputable def lowerExponent (p : ProbabilityMeasure X × X) : ℝ≥0∞ :=
  liminf (fun n : ℕ =>
    let mass := p.1.toMeasure (Metric.ball p.2 ((1 / 2 : ℝ) ^ (n + 1)))
    if mass = 0 then ⊤ else
      ENNReal.ofReal (-Real.log mass.toReal / ((n + 1 : ℕ) * Real.log 2))) atTop

theorem measurable_lowerExponent : Measurable (lowerExponent (X := X)) := by
  apply Measurable.liminf
  intro n
  have hm := measurable_ballMass (X := X) ((1 / 2 : ℝ) ^ (n + 1))
  exact Measurable.ite ((measurableSet_singleton 0).preimage hm) measurable_const
    (ENNReal.measurable_ofReal.comp ((Real.measurable_log.comp hm.ennreal_toReal).neg.div_const _))

/-- Essential supremum at a point sampled from the same perimeter measure. -/
noncomputable def perimeterExponent (μ : ProbabilityMeasure X) : ℝ≥0∞ :=
  essSup (fun x => lowerExponent (μ, x)) μ.toMeasure

theorem measurable_perimeterExponent : Measurable (perimeterExponent (X := X)) := by
  apply measurable_of_Iic
  intro a
  have hm := Kernel.measurable_kernel_prodMk_left (κ := perimeterKernel (X := X))
    (measurableSet_lt (measurable_const (a := a)) measurable_lowerExponent)
  convert (measurableSet_singleton (0 : ℝ≥0∞)).preimage hm using 1
  ext μ
  change essSup (fun x => lowerExponent (μ, x)) μ.toMeasure ≤ a ↔
    μ.toMeasure {x | a < lowerExponent (μ, x)} = 0
  rw [measure_eq_zero_iff_ae_notMem]
  simp only [mem_setOf_eq, not_lt]
  exact ⟨fun h => (ae_le_essSup (f := fun x => lowerExponent (μ, x))).mono
    (fun _ hx => hx.trans h), fun h => essSup_le_of_ae_le a h⟩

/-- Two laws of perimeter measures concentrated on distinct local exponents
are singular. The separating event is constructed from the measures alone. -/
theorem singular_perimeter_laws {P R : Measure (ProbabilityMeasure X)} {a b : ℝ≥0∞}
    (hab : a ≠ b) (hP : ∀ᵐ μ ∂P, perimeterExponent μ = a)
    (hR : ∀ᵐ μ ∂R, perimeterExponent μ = b) : P.MutuallySingular R := by
  refine ⟨perimeterExponent ⁻¹' {b}, (measurableSet_singleton b).preimage
    measurable_perimeterExponent, ?_, ?_⟩
  · rw [measure_eq_zero_iff_ae_notMem]
    exact hP.mono fun x hx hx' => hab (hx.symm.trans hx')
  · exact hR

end DiskDet.PerimeterDimension
