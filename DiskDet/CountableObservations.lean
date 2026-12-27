import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Tactic

/-! # Determining a random object by countably many observations

Two different laws on standard Borel sample spaces can be compared
without specifying the inverse of the observation map on bad paths.
Analytic separation is used on the two disjoint images of good paths.
-/

open MeasureTheory Set Filter
namespace DiskDet
noncomputable section

variable {Ω E : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace E]
  {μ ν : Measure Ω} {f g : Ω → ℕ → ℝ} {u v : Ω → E} {P Q : Ω → Prop}

omit [StandardBorelSpace Ω] in
private theorem full_set {p : Ω → Prop} (h : ∀ᵐ x ∂μ, p x) :
    ∃ S : Set Ω, S ⊆ {x | p x} ∧ MeasurableSet S ∧ ∀ᵐ x ∂μ, x ∈ S := by
  refine ⟨(toMeasurable μ {x | ¬ p x})ᶜ, ?_,(measurableSet_toMeasurable _ _).compl,?_⟩
  · intro x hx
    by_contra hn
    exact hx (subset_toMeasurable _ _ hn)
  · rw [ae_iff]
    simpa only [Set.notMem_compl_iff, setOf_mem_eq,measure_toMeasurable] using
      (show μ (toMeasurable μ {x | ¬ p x}) = 0 by rw [measure_toMeasurable]; exact ae_iff.mp h)

private theorem map_le_of_observations
    (hf : Measurable f) (hg : Measurable g) (hu : Measurable u) (hv : Measurable v)
    (h : μ.map f = ν.map g) (hp : ∀ᵐ x ∂μ, P x) (hq : ∀ᵐ y ∂ν, Q y)
    (he : ∀ x y, P x → Q y → f x = g y → u x = v y)
    (s : Set E) (hs : MeasurableSet s) : μ.map u s ≤ ν.map v s := by
  obtain ⟨A,hA,hA',ha⟩ := full_set hp
  obtain ⟨B,hB,hB',hb⟩ := full_set hq
  have hd : Disjoint (f '' (A ∩ u ⁻¹' s)) (g '' (B ∩ v ⁻¹' sᶜ)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,⟨hx,hxs⟩,rfl⟩ ⟨y,⟨hy,hys⟩,hxy⟩
    exact hys (show v y ∈ s from (he x y (hA hx) (hB hy) hxy.symm) ▸ (show u x ∈ s from hxs))
  obtain ⟨T,hT,hdT,hTm⟩ := ((hA'.inter (hu hs)).analyticSet_image hf).measurablySeparable
    ((hB'.inter (hv hs.compl)).analyticSet_image hg) hd
  rw [Measure.map_apply hu hs,Measure.map_apply hv hs]
  calc
    μ (u ⁻¹' s) ≤ μ.map f T := by
      rw [Measure.map_apply hf hTm]
      exact measure_mono_ae ((show ∀ᵐ x ∂μ, x ∈ A from ha).mono
        fun x hx hsx => hT ⟨x,⟨hx,hsx⟩,rfl⟩)
    _ = ν.map g T := by rw [h]
    _ ≤ ν (v ⁻¹' s) := by
      rw [Measure.map_apply hg hTm]
      apply measure_mono_ae
      filter_upwards [show ∀ᵐ y ∂ν, y ∈ B from hb] with y hy hyt
      by_contra hys
      exact Set.disjoint_left.mp hdT ⟨y,⟨hy,hys⟩,rfl⟩ hyt

theorem law_of_observations [IsFiniteMeasure ν]
    (hf : Measurable f) (hg : Measurable g) (hu : Measurable u) (hv : Measurable v)
    (h : ∀ I : Finset ℕ, μ.map (fun x (i : I) => f x i) =
      ν.map (fun x (i : I) => g x i))
    (hp : ∀ᵐ x ∂μ, P x) (hq : ∀ᵐ y ∂ν, Q y)
    (he : ∀ x y, P x → Q y → f x = g y → u x = v y) :
    μ.map u = ν.map v := by
  have heq : μ.map f = ν.map g := by
    let M : ∀ I : Finset ℕ, Measure (I → ℝ) := fun I => (ν.map g).map (I.restrict (π := fun _ => ℝ))
    letI (I : Finset ℕ) : IsFiniteMeasure (M I) := by unfold M; infer_instance
    apply IsProjectiveLimit.unique (P := M) _ (fun _ => rfl)
    intro I
    have hm : Measurable (I.restrict (π := fun _ => ℝ)) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply i.val
    unfold M
    rw [Measure.map_map hm hf, Measure.map_map hm hg]
    exact h I
  ext s hs
  exact le_antisymm (map_le_of_observations hf hg hu hv heq hp hq he s hs)
    (map_le_of_observations hg hf hv hu heq.symm hq hp
      (fun y x hy hx he' => (he x y hx hy he'.symm).symm) s hs)

end
end DiskDet

