import DiskDet.StripRestore

/-! The two time intervals in an absolute-time band separate as k grows.
Bound them by two translated central bands. No independence of bands is used. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Strip
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

open Sobolev ModeChange MobiusChart CriticalLocalization PerimeterDraw NearCritical
open UniformEmbedding SequenceLaw TwoCharge CriticalLength
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open scoped BoundedContinuousFunction
namespace Radius
variable {W : Type*} [MeasurableSpace W]

open Semicircle Real
namespace Fixed
variable {a : ℝ} {S T : Type} [MeasurableSpace S] [MeasurableSpace T]
  {P : Measure S} {Q : Measure T}

def Covered (P : Measure S) (l : Lateral S) : Prop :=
  ∀ k, ∃ f g : S → S, MeasurePreserving f P P ∧ MeasurePreserving g P P ∧
    ∀ᵐ s ∂P, l.part k s univ ≤ l.part 0 (f s) univ + l.part 0 (g s) univ

theorem twice {F : S → ℝ≥0∞} {f g : S → S} {Y : S → ℝ≥0∞}
    (hm : Measurable F) (hf : MeasurePreserving f P P) (hg : MeasurePreserving g P P)
    (hb : ∀ᵐ s ∂P, Y s ≤ F (f s) + F (g s)) :
    (∫⁻ s, Y s^(3/4:ℝ) ∂P) ≤
      (∫⁻ s, F s^(3/4:ℝ) ∂P) + (∫⁻ s, F s^(3/4:ℝ) ∂P) := by
  have h := hm.pow_const (3/4:ℝ)
  refine (lintegral_mono_ae (hb.mono fun s hs =>
    (ENNReal.rpow_le_rpow hs (by norm_num : (0:ℝ) ≤ 3/4)).trans
      (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)))).trans ?_
  rw [lintegral_add_left (show Measurable (fun s => F (f s)^(3/4:ℝ)) from h.comp hf.measurable)]
  exact (congrArg₂ (· + ·) (hf.lintegral_comp h) (hg.lintegral_comp h)).le

theorem Covered.bound {l : Lateral S} (h : Covered P l) (k : ℕ) :
    (∫⁻ s, l.part k s univ^(3/4:ℝ) ∂P) ≤
      (∫⁻ s, l.part 0 s univ^(3/4:ℝ) ∂P) + (∫⁻ s, l.part 0 s univ^(3/4:ℝ) ∂P) := by
  obtain ⟨_,_,hf,hg,hb⟩ := h k
  exact twice ((l.part 0).measurable_coe MeasurableSet.univ) hf hg hb

structure FreeBand (P : Measure S) (Q : Measure T) (l : Lateral S)
    (A : SmoothBasis) (ha : a ∈ Ioo (0:ℝ) 2) where
  path : T × BoundaryPoint → ℝ
  meas : Measurable path
  flip : T → T
  symmetry : MeasurePreserving flip Q Q
  reflect : ∀ t u, path (flip t,u) = -path (t,u)
  law : (P.prod Q).map (restored l a path) = freeSource.map (center A ha)
  cover : Covered P l

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {A : SmoothBasis} {ha : a ∈ Ioo (0:ℝ) 2} {l : Lateral S}

theorem FreeBand.central (h : FreeBand P Q l A ha) :
    (∫⁻ s, l.part 0 s univ ^ (3/4:ℝ) ∂P) ≤
      (∫⁻ x, center A ha x^(3/4:ℝ) ∂freeSource) +
      (∫⁻ x, center A ha x^(3/4:ℝ) ∂freeSource) := by
  have hp : MeasurePreserving (@Prod.fst S T) (P.prod Q) P := measurePreserving_fst
  have hf := (MeasurePreserving.id P).prod h.symmetry
  have he := congrArg (fun μ => ∫⁻ x, x^(3/4:ℝ) ∂μ) h.law
  have ht : Measurable (fun x : ℝ≥0∞ => x ^ (3/4:ℝ)) := measurable_id.pow_const _
  dsimp only at he
  rw [lintegral_map ht (restored_meas l a h.meas),lintegral_map ht (center_meas A ha)] at he
  rw [← he,← hp.lintegral_comp (((l.part 0).measurable_coe MeasurableSet.univ).pow_const (3/4:ℝ))]
  exact twice (restored_meas l a h.meas) (MeasurePreserving.id _) hf
    (ae_of_all _ (reflect_bound l a h.meas h.reflect))

theorem transferred :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ {a : ℝ} {ha : a ∈ Ioo (0:ℝ) 2} {l : Lateral S},
    FreeBand P Q l A ha → 2-a ≤ 1/128 →
    ∀ k, (∫⁻ s, l.part k s univ ^ (3/4:ℝ) ∂P) ≤ M := by
  obtain ⟨M,hM,hm⟩ := center_moment
  have hd := ENNReal.add_ne_top.mpr ⟨hM,hM⟩
  refine ⟨M+M+(M+M),ENNReal.add_ne_top.mpr ⟨hd,hd⟩,?_⟩
  intro a ha l h hb k
  have hx := h.central.trans (add_le_add (hm A ha hb) (hm A ha hb))
  exact (h.cover.bound k).trans (add_le_add hx hx)

end Fixed
end Radius
end DiskDet.TripleAction.Strip
