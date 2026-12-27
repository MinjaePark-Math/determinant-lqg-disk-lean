import DiskDet.PaperEmbedding

/-! One positive constant for the marked and joint formulas at any Haar normalization. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction.Paper
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
open Sobolev ModeChange MobiusChart CriticalLocalization PerimeterDraw NearCritical
open UniformEmbedding SequenceLaw TwoCharge Sobolev.Change
open Palm.MarkLimit.Block
open Strip.Radius.Fixed.Reconstruct.Moving (harmonicFamily paperConstant paperLength
  paperConstant_pos paperLength_meas harmonic_part marked_embedding uniform_embedding)
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
variable (A : SmoothBasis) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 2)

theorem perimeter_constant {C : ℝ} (hc : 0 < C) (d : ℝ) :
    perimeterLaw C d = ENNReal.ofReal C • perimeterLaw 1 d := by
  rw [perimeterLaw,perimeterLaw,← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext L
  simp only [Pi.smul_apply,smul_eq_mul,one_mul,ENNReal.ofReal_mul hc.le]

theorem integral_haar {M : Measure Triple} (hm : DiskHaar target M) :
    ∃ k : ℝ≥0∞, 0 < k ∧ k < ∞ ∧ ∀ (B₀ D : SmoothBasis) (p : ℝ), 0 < p →
      (∀ F : State → ℝ≥0∞, Measurable F →
        (∫⁻ w, markTest target F (fullPair B₀ (paperLength A ha) w)
          ∂diskLaw B₀ p (boundaryCharge a)) =
        k * ∫⁻ L, ∫⁻ g, ∫⁻ x, F (reembed target g x) ∂fullAt D p a L (harmonicFamily A ha)
          ∂M ∂perimeterLaw 1 (1 + 2 * boundaryCharge a / a)) ∧
      (∀ F : Pair → ℝ≥0∞, Measurable F →
        (∫⁻ w, F (fullPair B₀ (paperLength A ha) w) ∂diskLaw B₀ p (boundaryCharge a)) =
        k * ∫⁻ L, ∫⁻ g, ∫⁻ x, F (weyl target (x.1,g),push g target x.2)
          ∂fullAt D p a L (harmonicFamily A ha) ∂M ∂perimeterLaw 1 (1 + 2 * boundaryCharge a / a)) := by
  obtain ⟨c,hc,ht,rfl⟩ := haar_multiple target hm
  have hp := paperConstant_pos A ha
  refine ⟨ENNReal.ofReal (paperConstant A ha) * c⁻¹,
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hp).ne' (ENNReal.inv_ne_zero.mpr ht),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.inv_lt_top.mpr (pos_of_ne_zero hc)),?_⟩
  intro B₀ D p h
  constructor
  · intro F hf
    rw [Strip.Radius.Fixed.Reconstruct.Moving.marked_embedding A ha B₀ D p h _ hf,perimeter_constant hp]
    simp only [lintegral_smul_measure,smul_eq_mul,lintegral_const_mul' c _ ht]
    rw [← mul_assoc, mul_assoc _ c⁻¹ c, ENNReal.inv_mul_cancel hc ht, mul_one]
  · intro F hf
    rw [(uniform_embedding A ha).2.1 B₀ D p h _ hf,perimeter_constant hp]
    simp only [lintegral_smul_measure,smul_eq_mul,lintegral_const_mul' c _ ht]
    rw [← mul_assoc, mul_assoc _ c⁻¹ c, ENNReal.inv_mul_cancel hc ht, mul_one]

end DiskDet.TripleAction.Paper
