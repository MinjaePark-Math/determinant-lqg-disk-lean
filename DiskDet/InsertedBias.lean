import DiskDet.InsertMoment

/-! # Normalizing the perimeter bias and transferring the radial dimension -/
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

open PerimeterDimension

def biasLaw (a : ℝ) (C : (ℕ → ℝ) → FiniteMeasure Boundary) :=
  (Pstd).withDensity (DiskDet.Boundary.normalize Pstd (fun x => ENNReal.ofReal (moment a C x)))

theorem bias_ac (a : ℝ) (C : (ℕ → ℝ) → FiniteMeasure Boundary) :
    biasLaw a C ≪ Pstd := withDensity_absolutelyContinuous _ _

theorem bias_probability {a : ℝ} (ha : 0 < a) (hlo : 4/3 ≤ a^2) (hhi : a^2 ≤ 2)
    {C : (ℕ → ℝ) → FiniteMeasure Boundary}
    (hm : Measurable (fun x => (C x : Measure Boundary)))
    (he : (Pstd).bind (fun x => (C x : Measure Boundary)) = arcLaw)
    (hp : ∀ᵐ x ∂Pstd, 0 < perimeter a C x ∧ perimeter a C x < ⊤) :
    IsProbabilityMeasure (biasLaw a C) := by
  apply DiskDet.Boundary.normalize_isProbability Pstd (moment_meas a hm).ennreal_ofReal _
    (moment_finite ha hlo hhi hm he)
  intro hzero
  have hh := (lintegral_eq_zero_iff (moment_meas a hm).ennreal_ofReal).mp hzero
  obtain ⟨x,hx,hz⟩ := (hp.and hh).exists
  have ht : 0 < moment a C x :=
    Real.rpow_pos_of_pos (ENNReal.toReal_pos hx.1.ne' hx.2.ne) _
  exact (ENNReal.ofReal_pos.mpr ht).ne' hz

/-- A probability law built from the radial limit in the first-moment
range. Its identification with the three-marked quantum disk is separate. -/
theorem biased_circle {a : ℝ} (ha : 0 < a) (hlo : 4/3 ≤ a^2) (hhi : a^2 ≤ 2) :
    ∃ C : (ℕ → ℝ) → FiniteMeasure Boundary,
      Measurable (fun x => (C x : Measure Boundary)) ∧
      (∀ (r : ℕ → ℝ) (hr : ∀ i, 0 < r i ∧ r i < 1), Tendsto r atTop (𝓝 1) →
        CriticalLength.InProbability Pstd
          (fun i => radialMeasure arcLaw a (hr i).1 (hr i).2) C) ∧
      Integrable (moment a C) Pstd ∧ IsProbabilityMeasure (biasLaw a C) ∧
      ∀ᵐ x ∂biasLaw a C,
        let μ := rawLength a (C x)
        0 < μ univ ∧ μ univ < ⊤ ∧ μ.support = univ ∧ NoAtoms μ ∧
        IsProbabilityMeasure (unit μ) ∧
        fullMassDimension (unit μ) = ENNReal.ofReal (1-a^2/4) := by
  have ha' : a < 2 := by nlinarith
  obtain ⟨s,C,hs,hm,hl,_,hf⟩ := subcritical_exists ha ha'
  have he := intensity ha ha' hs.tendsto_atTop hm hl
  have hfin := finite_raw (Complex.isPrimitiveRoot_exp 3 (by decide))
    ha ha' hs.tendsto_atTop hm hl
  have hprop : ∀ᵐ x ∂Pstd,
      let μ := rawLength a (C x)
      0 < μ univ ∧ μ univ < ⊤ ∧ μ.support = univ ∧ NoAtoms μ ∧
      IsProbabilityMeasure (unit μ) ∧
      fullMassDimension (unit μ) = ENNReal.ofReal (1-a^2/4) := by
    filter_upwards [hfin,hf,no_atoms_of_weak_limit ha ha' hs.tendsto_atTop hl,
      Thick.exact_dimension ha ha' hs.tendsto_atTop hm hl hf] with x h₀ hx hna hd
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := length_properties a (C x) hx h₀
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆.trans hd⟩
  refine ⟨C,hm,?_,moment_integrable ha hlo hhi hm he,bias_probability ha hlo hhi hm he
    (hprop.mono fun _ h => ⟨h.1,h.2.1⟩),(bias_ac a C).ae_le hprop⟩
  intro r hr ht
  exact Arbitrary.arbitrary_sequence ha ha' hs.tendsto_atTop hl (fun i => ⟨r i,hr i⟩) ht

end Insert

end Barrier

end Chart
end DiskDet.Sobolev

