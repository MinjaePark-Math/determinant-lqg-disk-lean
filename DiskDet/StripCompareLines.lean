import DiskDet.StripWindowLimit

/-! Comparing integral laws under two probability measures using a product sample. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace DiskDet.DiameterGreen.Sampling
open TripleAction.Strip.Radius CriticalLength
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000

variable {S : Type*} [MeasurableSpace S]
  {P Q : Measure S} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem compare_limits {Z : Type*} [MeasurableSpace Z] [TopologicalSpace Z] [BorelSpace Z]
    [TopologicalSpace.PseudoMetrizableSpace Z] [T2Space Z] {X Y : ℕ → S → Z} {U V : S → Z}
    (hx : ∀ n, Measurable (X n)) (hy : ∀ n, Measurable (Y n))
    (hu : Measurable U) (hv : Measurable V)
    (hX : InProbability P X U) (hY : InProbability Q Y V)
    (he : ∀ n, P.map (X n) = Q.map (Y n)) : P.map U = Q.map V := by
  have h₁ := TripleAction.Strip.Radius.weak_limit (⟨P,inferInstance⟩ : ProbabilityMeasure S) hx hu hX
  have h₂ := TripleAction.Strip.Radius.weak_limit (⟨Q,inferInstance⟩ : ProbabilityMeasure S) hy hv hY
  let μ : ProbabilityMeasure S := ⟨P,inferInstance⟩
  let ν : ProbabilityMeasure S := ⟨Q,inferInstance⟩
  have hh : (fun n => μ.map (hx n).aemeasurable) = fun n => ν.map (hy n).aemeasurable :=
    funext fun n => Subtype.ext (he n)
  rw [hh] at h₁
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique h₁ h₂)

theorem compare_lines {F G : S × ℝ → ℝ≥0∞} (hf : Measurable F) (hg : Measurable G)
    (hl : ∀ n : ℕ, ∀ t : Fin n → ℝ, (∀ i, t i ≠ 0) →
      P.map (fun x i => F (x,t i)) = Q.map (fun x i => G (x,t i))) :
    P.map (total volume F) = Q.map (total volume G) := by
  let X := fun p : (S × S) × ℝ => F (p.1.1,p.2)
  let Y := fun p : (S × S) × ℝ => G (p.1.2,p.2)
  have hx : Measurable X := hf.comp (measurable_fst.fst.prodMk measurable_snd)
  have hy : Measurable Y := hg.comp (measurable_fst.snd.prodMk measurable_snd)
  have hp : MeasurePreserving Prod.fst (P.prod Q) P := measurePreserving_fst
  have hq : MeasurePreserving Prod.snd (P.prod Q) Q := measurePreserving_snd
  have hh {Z : Type} [MeasurableSpace Z] {U V : S → Z} (hu : Measurable U) (hv : Measurable V) :
      (P.prod Q).map (U ∘ Prod.fst) = (P.prod Q).map (V ∘ Prod.snd) ↔ P.map U = Q.map V := by
    rw [← Measure.map_map hu hp.measurable,← Measure.map_map hv hq.measurable,hp.map_eq,hq.map_eq]
  apply (hh (U := total volume F) (V := total volume G) hf.lintegral_prod_right' hg.lintegral_prod_right').mp
  apply line_law hx hy
  intro n t ht
  exact (hh (measurable_pi_lambda _ (fun i =>
    hf.comp (measurable_id.prodMk (measurable_const (a := t i)))))
    (measurable_pi_lambda _ (fun i =>
      hg.comp (measurable_id.prodMk (measurable_const (a := t i)))))).mpr (hl n t ht)

end DiskDet.DiameterGreen.Sampling
