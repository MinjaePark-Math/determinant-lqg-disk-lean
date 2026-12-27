import DiskDet.BarrierObstruction
import DiskDet.DiskCriterion

/-! # Theorem 1.5, necessity for the actual disk law

Restriction to a positive scalar leaves the Fourier coordinates standard.
The mark may depend on the entire field. Invariance gives a vanishing
upper bound on distance cost, contradicting the finite-radius estimates
if the boundary charge is below two.
-/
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

open Barrier

theorem mark_necessity (B : SmoothBasis) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hmark : Marked (diskLaw B p q) change move) : 2 ≤ q := by
  by_contra! hlt
  obtain ⟨a,hqa,ha⟩ := exists_between hlt
  have ha₀ := hq.trans hqa
  obtain ⟨J,hJ,hpres⟩ := hmark
  have hF : MeasurePreserving Prod.fst J (diskLaw B p q) := ⟨measurable_fst,hJ⟩
  let c₀ := fun w : H0 × Boundary => constantPart B w.1
  let P := (mass q)⁻¹ • J.restrict {w | 0 < c₀ w}
  have hm : MeasurableSet {h | 0 < constantPart B h} :=
    measurableSet_lt measurable_const (measurable_constantPart B)
  have hc : Measurable c₀ := (measurable_constantPart B).comp measurable_fst
  have hf : MeasurePreserving Prod.fst P (positive B p q) :=
    (hF.restrict_preimage hm).smul_measure (mass q)⁻¹
  haveI : IsProbabilityMeasure P := by
    constructor
    have h := (prob_positive B hp hq).measure_univ
    rw [← hf.map_eq,Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ] at h
    exact h
  let Y := noise B q ∘ (Prod.fst : H0 × Boundary → H0)
  have hy : MeasurePreserving Y P Pstd := (noise_law B hp hq).comp hf
  have hrot : RotationInvariant P Prod.snd := by
    apply rotation_restrict measurable_snd J (mass q)⁻¹ c₀ hc rfl
    intro u hu
    exact ⟨_,hpres (rotate u hu),hF.quasiMeasurePreserving.ae (rotation_constant B hp hq u hu),
      ae_of_all _ fun w => rotate_move u hu w.2⟩
  have hd := ENNReal.tendsto_ofReal ((bound_tendsto hqa ha).comp scale_top)
  rw [ENNReal.ofReal_zero] at hd
  apply obstruction ha₀ ha hy measurable_snd hd
  intro n z
  let H := fun w => X n (Y w) z
  have hH : Measurable H := (slice (Xmeas n) z).comp hy.measurable
  have hG : P.map H = gaussianReal 0 (2 * scale n).toNNReal := by
    change P.map ((fun x => X n x z) ∘ Y) = _
    rw [← Measure.map_map (slice (Xmeas n) z) hy.measurable,hy.map_eq]
    exact fourier_gaussian (Rpos n) (Rlt n) (Rspec n) z
  have ht : ∀ᵐ h ∂diskLaw B p q,
      constantPart B (change h (translate (V n z))) =
        constantPart B h + X n (noise B q h) z / q - scale n := by
    filter_upwards [translation_constant B hp hq (Rpos n) (Rlt n) (Rspec n) z,
      observed_eq B hp hq (Rpos n) (Rlt n) z] with h h1 h2
    rw [← h2] at h1
    exact h1
  have hx (w : H0 × Boundary) :
      diskMap (↑(R n) * z.val) ((translate (V n z)).move w.2).val = w.2.val := by
    simpa only [V,radialPoint_eq (Rpos n) (Rlt n)] using translate_move (V n z) w.2
  have hcost := mark_bound measurable_snd hrot J (mass q)⁻¹ c₀ hc rfl hq (Rpos n).le
    (Rlt n) (Rspec n) H z _ (hpres (translate (V n z))) (hF.quasiMeasurePreserving.ae ht)
    (ae_of_all _ hx)
  have hb := radial_estimate hqa ha ha₀.le (Rpos n).le (scale_pos n).le Prod.snd z hH hG hcost
  simpa only [distanceCost,W,density,Rtime,H,X,Function.comp_apply] using hb

theorem embedding_necessity (M : Measure Chart) [M.IsHaarMeasure]
    (B : SmoothBasis) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h : Embedded (diskLaw B p q) M change sectionField) : 2 ≤ q :=
  mark_necessity B hp hq (embedding_to_mark M B hp hq h)

theorem criterion_of_marginal (M : Measure Chart) [M.IsHaarMeasure]
    (B : SmoothBasis) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ρ : ℝ → Ensemble)
    (hf : ∀ β : ℝ, 0 < β → β ≤ 2 → q = 2 / β + β / 2 →
      ∃ C : ℝ, 0 < C ∧ FieldMarginal M B (ρ β) p q β C) :
    (2 ≤ q ↔ Embedded (diskLaw B p q) M change sectionField) ∧
    (2 ≤ q ↔ Marked (diskLaw B p q) change move) := by
  have h1 : 2 ≤ q → Embedded (diskLaw B p q) M change sectionField := by
    intro h
    obtain ⟨β,⟨hb,hb',he⟩,_⟩ := (beta_unique_iff q).mpr h
    obtain ⟨C,_,hF⟩ := hf β hb hb' he
    obtain ⟨hs,hu,_⟩ := mixture_unique M B (ρ β) hp hq hb he hF
    exact ⟨_,hs,hu⟩
  have h2 := embedding_to_mark M B hp hq
  have h3 := mark_necessity B hp hq
  exact ⟨⟨h1,h3 ∘ h2⟩,⟨h2 ∘ h1,h3⟩⟩

end Chart
end DiskDet.Sobolev

