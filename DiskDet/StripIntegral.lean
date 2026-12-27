import DiskDet.StripTruncation
import DiskDet.Loops

/-! Extension to nonnegative integrals by truncation. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace DiskDet.DiameterGreen.Sampling
open TripleAction.Strip.Radius CriticalLength
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
  {P : Measure S} {Q : Measure T} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

def Same (P : Measure S) (F G : S × T → ℝ≥0∞) (E : Set T) : Prop :=
  ∀ n : ℕ, ∀ t : Fin n → T, (∀ i, t i ∈ E) →
    P.map (fun x i => F (x,t i)) = P.map (fun x i => G (x,t i))

omit [IsProbabilityMeasure P] in
theorem transport {F G : S × T → ℝ≥0∞} {Z : Type*} [MeasurableSpace Z]
    (hf : Measurable F) (hg : Measurable G) {E : Set T} (h : Same P F G E)
    (φ : T → ℝ≥0∞ → Z) (hφ : ∀ t, Measurable (φ t)) (n : ℕ) (t : Fin n → T)
    (ht : ∀ i, t i ∈ E) :
    P.map (fun x i => φ (t i) (F (x,t i))) = P.map (fun x i => φ (t i) (G (x,t i))) := by
  let H := fun v : Fin n → ℝ≥0∞ => fun i => φ (t i) (v i)
  have hm : Measurable H := measurable_pi_lambda _ (fun i => (hφ _).comp (measurable_pi_apply i))
  have hh {K : S × T → ℝ≥0∞} (hk : Measurable K) :
      P.map (fun x i => φ (t i) (K (x,t i))) = (P.map (fun x i => K (x,t i))).map H :=
    (Measure.map_map hm (measurable_pi_lambda _ (fun i => hk.comp
      (measurable_id.prodMk (measurable_const (a := t i)))))).symm
  rw [hh hf,hh hg,h n t ht]

def total (Q : Measure T) (F : S × T → ℝ≥0∞) (x : S) := ∫⁻ t, F (x,t) ∂Q

theorem nonnegative_law {F G : S × T → ℝ≥0∞} (hf : Measurable F) (hg : Measurable G)
    {E : Set T} (he : ∀ᵐ t ∂Q, t ∈ E) (hl : Same P F G E) :
    P.map (total Q F) = P.map (total Q G) := by
  let H := fun (K : S × T → ℝ≥0∞) n x => ENNReal.ofReal (value Q (trunc K n) x)
  have hm {K : S × T → ℝ≥0∞} (hk : Measurable K) (n : ℕ) : Measurable (H K n) :=
    (trunc_meas hk n).stronglyMeasurable.integral_prod_right'.measurable.ennreal_ofReal
  have ht {K : S × T → ℝ≥0∞} (hk : Measurable K) : InProbability P (H K) (total Q K) :=
    fun _ hu => ⟨id,strictMono_id,ae_of_all _ fun x =>
      (trunc_limit (Q := Q) hk x).comp hu.tendsto_atTop⟩
  refine mass_law (hm hf) (hm hg) hf.lintegral_prod_right' hg.lintegral_prod_right'
    (ht hf) (ht hg) ?_
  intro n
  have hx := integral_law (trunc_meas hf n) (trunc_meas hg n)
    (ae_of_all P (trunc_int hf n)) (ae_of_all P (trunc_int hg n)) he
    (transport hf hg hl (fun _ y => (min y n).toReal)
      (fun _ => (measurable_id.min measurable_const).ennreal_toReal))
  have hz {K : S × T → ℝ≥0∞} (hk : Measurable K) : P.map (H K n) =
      (P.map (value Q (trunc K n))).map ENNReal.ofReal :=
    (Measure.map_map ENNReal.measurable_ofReal (show Measurable (value Q (trunc K n)) from
      (trunc_meas hk n).stronglyMeasurable.integral_prod_right'.measurable)).symm
  rw [hz hf,hz hg,hx]

end DiskDet.DiameterGreen.Sampling
