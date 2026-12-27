import DiskDet.StripProbability
import DiskDet.Loops

/-! A jointly measurable integrable process has its integral law determined
by its finite-dimensional laws. One deterministic sampling sequence works
almost surely for both processes by the strong law and Fubini. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace DiskDet.DiameterGreen.Sampling
open TripleAction.Strip.Radius CriticalLength
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
  {P : Measure S} {Q : Measure T} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

def average (F : S × T → ℝ) (u : ℕ → T) (n : ℕ) (x : S) :=
  (∑ i ∈ Finset.range n, F (x,u i)) / n

def value (Q : Measure T) (F : S × T → ℝ) (x : S) := ∫ t, F (x,t) ∂Q

theorem sample_limit {F : S × T → ℝ} (hf : Measurable F)
    (hi : ∀ᵐ x ∂P, Integrable (fun t => F (x,t)) Q) :
    ∀ᵐ u ∂Measure.infinitePi (fun _ : ℕ => Q), ∀ᵐ x ∂P,
      Tendsto (fun n => average F u n x) atTop (𝓝 (value Q F x)) := by
  let H := fun n (p : S × (ℕ → T)) => average F p.2 n p.1 - value Q F p.1
  have hm (n) : Measurable (H n) := by
    have hv : Measurable (value Q F) := hf.stronglyMeasurable.integral_prod_right'.measurable
    exact ((Finset.measurable_sum _ fun i _ =>
      hf.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).div_const
        (n:ℝ)).sub (hv.comp measurable_fst)
  have hh : MeasurableSet {p : S × (ℕ → T) |
      Tendsto (fun n => average F p.2 n p.1) atTop (𝓝 (value Q F p.1))} := by
    convert measurableSet_tendsto (l := atTop) (𝓝 0) hm using 1
    ext z
    exact tendsto_sub_nhds_zero_iff.symm
  apply (Measure.ae_ae_comm (p := fun x u =>
    Tendsto (fun n => average F u n x) atTop (𝓝 (value Q F x))) hh).mp
  filter_upwards [hi] with x hx
  let L := Measure.infinitePi (fun _ : ℕ => Q)
  let f := fun t => F (x,t)
  let X := fun i (u : ℕ → T) => f (u i)
  have hfm : Measurable f := hf.comp measurable_prodMk_left
  have hd (i) : IdentDistrib (X i) f L Q := by
    have hp := measurePreserving_eval_infinitePi (fun _ : ℕ => Q) i
    exact ⟨(hfm.comp hp.measurable).aemeasurable,hfm.aemeasurable,
      (Measure.map_map hfm hp.measurable).symm.trans (congrArg (Measure.map f) hp.map_eq)⟩
  have hind : iIndepFun X L :=
    iIndepFun_infinitePi (μ := fun _ : ℕ => Q) (X := fun _ => f) (fun _ => hfm)
  have hl := strong_law_ae_real X ((hd 0).integrable_iff.mpr hx)
    (fun i j h => hind.indepFun h) (fun i => (hd i).trans (hd 0).symm)
  rw [(hd 0).integral_eq] at hl
  exact hl


theorem mass_law {Z : Type*} [MeasurableSpace Z] [TopologicalSpace Z] [BorelSpace Z]
    [TopologicalSpace.PseudoMetrizableSpace Z] [T2Space Z] {X Y : ℕ → S → Z} {U V : S → Z}
    (hx : ∀ n, Measurable (X n)) (hy : ∀ n, Measurable (Y n))
    (hu : Measurable U) (hv : Measurable V)
    (hX : InProbability P X U) (hY : InProbability P Y V)
    (he : ∀ n, P.map (X n) = P.map (Y n)) : P.map U = P.map V := by
  let μ : ProbabilityMeasure S := ⟨P,inferInstance⟩
  have h₁ := weak_limit μ hx hu hX
  have h₂ := weak_limit μ hy hv hY
  have hh : (fun n => μ.map (hx n).aemeasurable) = fun n => μ.map (hy n).aemeasurable :=
    funext fun n => Subtype.ext (he n)
  rw [hh] at h₁
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique h₁ h₂)

theorem integral_law {F G : S × T → ℝ} (hf : Measurable F) (hg : Measurable G)
    (hi : ∀ᵐ x ∂P, Integrable (fun t => F (x,t)) Q)
    (hj : ∀ᵐ x ∂P, Integrable (fun t => G (x,t)) Q)
    {E : Set T} (he : ∀ᵐ t ∂Q, t ∈ E)
    (hl : ∀ n : ℕ, ∀ t : Fin n → T, (∀ i, t i ∈ E) →
      P.map (fun x i => F (x,t i)) = P.map (fun x i => G (x,t i))) :
    P.map (value Q F) = P.map (value Q G) := by
  have hu : ∀ᵐ u ∂Measure.infinitePi (fun _ : ℕ => Q), ∀ i, u i ∈ E :=
    ae_all_iff.mpr fun i => (measurePreserving_eval_infinitePi
      (fun _ : ℕ => Q) i).quasiMeasurePreserving.ae he
  obtain ⟨u,hu,h₁,h₂⟩ := (hu.and ((sample_limit hf hi).and (sample_limit hg hj))).exists
  have hm {K : S × T → ℝ} (hk : Measurable K) (n : ℕ) : Measurable (average K u n) :=
    (Finset.measurable_sum _ fun i _ =>
      hk.comp (measurable_id.prodMk (measurable_const (a := u i)))).div_const _
  refine mass_law (hm hf) (hm hg) hf.stronglyMeasurable.integral_prod_right'.measurable
    hg.stronglyMeasurable.integral_prod_right'.measurable ?_ ?_ ?_
  · intro f h
    exact ⟨id,strictMono_id,h₁.mono fun _ hx => hx.comp h.tendsto_atTop⟩
  · intro f h
    exact ⟨id,strictMono_id,h₂.mono fun _ hx => hx.comp h.tendsto_atTop⟩
  intro n
  let a := fun y : Fin n → ℝ => (∑ i, y i) / n
  have ha : Measurable a := (Finset.measurable_sum _ fun i _ => measurable_pi_apply i).div_const _
  have hb {K : S × T → ℝ} (hk : Measurable K) : P.map (average K u n) =
      (P.map (fun x (i : Fin n) => K (x,u i))).map a := by
    have hh : Measurable (fun x (i : Fin n) => K (x,u i)) :=
      measurable_pi_lambda _ fun _ => hk.comp (measurable_id.prodMk measurable_const)
    rw [Measure.map_map ha hh]
    apply congrArg (Measure.map · P)
    funext x
    simp [average,a,Finset.sum_range]
  rw [hb hf,hb hg,hl n (fun i => u i.val) (fun i => hu i.val)]

end DiskDet.DiameterGreen.Sampling
