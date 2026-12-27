import DiskDet.InsertCubic
import DiskDet.HarmonicCircle

/-! # Boundary insertions and normalization on the centered harmonic field -/
open MeasureTheory Complex Set Metric Filter InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicKernel

namespace Chart
open HarmonicMass HalfPlane
local notation "Pstd" => Loops.coordinateLaw 1
attribute [local instance] prob_std

variable (c : Chart) {ι : Type} [Fintype ι]

open UniformEmbedding ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Barrier

namespace Insert

open ModeChange.Subcritical PerimeterDimension

theorem raw_meas (a : ℝ) : Measurable (rawLength a) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  simp_rw [rawLength,withDensity_apply _ hS,← lintegral_indicator hS]
  exact Measure.measurable_lintegral ((jac_meas a).indicator hS)

theorem equivalent (a : ℝ) (μ : Measure Boundary) [NoAtoms μ] :
    rawLength a μ ≪ μ ∧ μ ≪ rawLength a μ :=
  ⟨withDensity_absolutelyContinuous _ _,withDensity_absolutelyContinuous'
    (jac_meas a).aemeasurable (jac_positive (Complex.isPrimitiveRoot_exp 3 (by decide)) a μ)⟩

theorem length_properties (a : ℝ) (μ : Measure Boundary) [NoAtoms μ]
    (hs : μ.support = univ) (hf : IsFiniteMeasure (rawLength a μ)) :
    0 < rawLength a μ univ ∧ rawLength a μ univ < ⊤ ∧
      (rawLength a μ).support = univ ∧ NoAtoms (rawLength a μ) ∧
      IsProbabilityMeasure (unit (rawLength a μ)) ∧
      fullMassDimension (unit (rawLength a μ)) = fullMassDimension μ := by
  obtain ⟨h₁,h₂⟩ := equivalent a μ
  have he : (rawLength a μ).support = univ :=
    (Subset.antisymm h₁.support_mono h₂.support_mono).trans hs
  let z : Boundary := ⟨1,norm_one⟩
  have hz : z ∈ (rawLength a μ).support := by simp [he]
  exact ⟨(Measure.mem_support_iff_forall z).mp hz univ univ_mem,measure_lt_top _ _,he,
    ⟨fun w => h₁ (measure_singleton w)⟩,unit_prob _ he,
    (unit_dim _).trans (dimension_of_equivalent h₁ h₂)⟩

/-- The three insertions applied to the radial circle limit. This
does not yet identify the semicircle normalization or the disk law. -/
theorem inserted_circle (B : SmoothBasis) {a : ℝ} (ha : 0 < a) (ha' : a < 2) :
    ∃ F : H0 → FiniteMeasure Boundary,
      Measurable (fun h => (F h : Measure Boundary)) ∧
      Measurable (fun h => rawLength a (F h)) ∧
      (∀ (r : ℕ → ℝ) (hr : ∀ i, 0 < r i ∧ r i < 1), Tendsto r atTop (𝓝 1) →
        CriticalLength.InProbability Pstd
          (fun i => radialMeasure arcLaw a (hr i).1 (hr i).2) (F ∘ Raw.harmonicPart)) ∧
      ∀ᵐ x ∂Pstd,
                   let μ := rawLength a (F (Raw.harmonicPart x))
                   0 < μ univ ∧ μ univ < ⊤ ∧ μ.support = univ ∧ NoAtoms μ ∧
                   IsProbabilityMeasure (unit μ) ∧
                   fullMassDimension (unit μ) = ENNReal.ofReal (1-a^2/4) := by
  obtain ⟨s,C,hs,hm,hl,_,hf⟩ := subcritical_exists ha ha'
  have hr := hm.comp (Raw.measurable_read B)
  refine ⟨C ∘ Raw.read B,hr,(raw_meas a).comp hr,?_,?_⟩
  · intro r hr' ht u hu
    have h := Arbitrary.arbitrary_sequence ha ha' hs.tendsto_atTop hl
      (fun i => ⟨r i,hr' i⟩) ht
    obtain ⟨v,hv,ht'⟩ := h u hu
    refine ⟨v,hv,?_⟩
    filter_upwards [ht',harmonic_read B] with x hx he
    simp only [Function.comp_apply,he]
    exact hx
  · have hfin := finite_raw (Complex.isPrimitiveRoot_exp 3 (by decide))
      ha ha' hs.tendsto_atTop hm hl
    filter_upwards [hfin,hf,no_atoms_of_weak_limit ha ha' hs.tendsto_atTop hl,
      Thick.exact_dimension ha ha' hs.tendsto_atTop hm hl hf,harmonic_read B]
      with x h₀ hx hna hd he
    simp only [Function.comp_apply,he]
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := length_properties a (C x) hx h₀
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆.trans hd⟩

end Insert

end Barrier

end Chart
end DiskDet.Sobolev

