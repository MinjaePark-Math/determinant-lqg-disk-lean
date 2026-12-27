import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic

/-! # Harmonic recovery at arbitrary perimeters from uniform embedding

The chart parameter a includes both the perimeter and the coordinate map.
All perimeters use the same centered field and the same unit length record.
-/

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace DiskDet.HarmonicRecovery

variable {Ω A H B : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
  [MeasurableSpace H] [MeasurableSpace B]

def scale (s c : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (s * c))

theorem cancel_length {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (c : ℝ) (ν : Measure B) :
    scale (-s) (c + Real.log L / s) • (ENNReal.ofReal L • ν) = scale (-s) c • ν := by
  rw [smul_smul, scale, scale, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 2
  calc
    _ = Real.exp (-(s) * (c + Real.log L / s)) * Real.exp (Real.log L) := by
      rw [Real.exp_log hL]
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring

theorem pull_back (ψ : B ≃ᵐ B) (s c : ℝ) (ν θ : Measure B)
    (he : ν.map ψ.symm = scale s c • θ) :
    θ.map ψ = scale (-s) c • ν := by
  have hh := congrArg (Measure.map ψ) he
  rw [Measure.map_map ψ.measurable ψ.symm.measurable, Measure.map_smul] at hh
  have hi : (ψ : B → B) ∘ ψ.symm = id := by ext x; simp
  rw [hi, Measure.map_id] at hh
  rw [hh, smul_smul, scale, scale, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_smul]

/-- Uniform embedding disintegrated over a nonzero measure of parameters.
The first component is the transformed harmonic field. The second is the
length measure transported by the inverse chart. -/
def embedded (ψ : A → B ≃ᵐ B) (L : A → ℝ) (field : A → Ω → H)
    (ν : Ω → Measure B) (a : A) (ω : Ω) : H × Measure B :=
  (field a ω, (ENNReal.ofReal (L a) • ν ω).map (ψ a).symm)

theorem recovery
    (P : Measure Ω) (m : Measure A) [NeZero m] (U : Measure (H × Measure B))
    (ψ : A → B ≃ᵐ B) (L : A → ℝ) (hL : ∀ a, 0 < L a)
    (s : ℝ) (hs : 0 < s) (h : Ω → H) (c : Ω → ℝ) (ν : Ω → Measure B)
    (field : A → Ω → H) (chart : A → H → H) (hm : ∀ a, Measurable (chart a))
    (J : H → Measure B) (hJ : Measurable J)
    (hgraph : MeasurableSet {z : H × Measure B | z.2 ≠ J z.1})
    (free : ∀ᵐ z ∂U, z.2 = J z.1)
    (uniform : ∀ S : Set (H × Measure B), MeasurableSet S →
      Measurable (fun a => P (embedded ψ L field ν a ⁻¹' S)) ∧
      U S = ∫⁻ a, P (embedded ψ L field ν a ⁻¹' S) ∂m)
    (cov : ∀ a, ∀ᵐ ω ∂P, J (field a ω) =
      scale s (c ω + Real.log (L a) / s) • J (chart a (h ω))) :
    ∃ R : H → Measure B, Measurable R ∧
      ∀ᵐ ω ∂P, ∀ r : ℝ, 0 < r →
        R (h ω) = scale (-s) (c ω + Real.log r / s) • (ENNReal.ofReal r • ν ω) := by
  obtain ⟨hmeas, heq⟩ := uniform _ hgraph
  rw [ae_iff.mp free] at heq
  obtain ⟨a, ha⟩ := ((lintegral_eq_zero_iff hmeas).mp heq.symm).exists
  have hg : ∀ᵐ ω ∂P, (ENNReal.ofReal (L a) • ν ω).map (ψ a).symm = J (field a ω) :=
    ae_iff.mpr ha
  refine ⟨fun y => (J (chart a y)).map (ψ a),
    (Measure.measurable_map _ (ψ a).measurable).comp (hJ.comp (hm a)), ?_⟩
  filter_upwards [hg, cov a] with ω hω hc
  intro r hr
  rw [pull_back (ψ a) _ _ _ _ (hω.trans hc), cancel_length hs (hL a), cancel_length hs hr]

end DiskDet.HarmonicRecovery
