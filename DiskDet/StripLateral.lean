import DiskDet.StripWindowCoupling

/-! Derive the endpoint moment by Fatou. All estimates on the lateral
part are now needed on a single band if its distribution is stationary. -/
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

variable {S T : Type} [MeasurableSpace S] [MeasurableSpace T]
  {P : Measure S} {Q : Measure T} {c : ℕ → ℝ} {M : ℝ≥0∞}
  {L : ℕ → Lateral S} {l : Lateral S}

theorem lateral_endpoint {k : ℕ}
    (hl : InProbability P (fun n => (L n).onBand k) (l.onBand k))
    (he : ∀ n, (∫⁻ s, (L n).part k s univ ^ (3/4:ℝ) ∂P) ≤ M) :
    (∫⁻ s, l.part k s univ ^ (3/4:ℝ) ∂P) ≤ M := by
  obtain ⟨u,_,hu⟩ := hl id strictMono_id
  let F := fun n s => (L (u n)).part k s univ ^ (3/4:ℝ)
  have hm (n : ℕ) : Measurable (F n) :=
    (((L (u n)).part k).measurable_coe MeasurableSet.univ).pow_const _
  refine le_trans (lintegral_mono_ae ?_) ((lintegral_liminf_le hm).trans
    (liminf_le_of_frequently_le (Eventually.of_forall fun n => he (u n)).frequently))
  filter_upwards [hu] with s hs
  have ht : Tendsto (fun n => (L (u n)).part k s univ) atTop (𝓝 (l.part k s univ)) := by
    have hh := ENNReal.tendsto_coe.mpr hs.mass
    simp only [FiniteMeasure.ennreal_mass] at hh
    exact hh
  exact ((ENNReal.continuous_rpow_const (y := 3/4)).continuousAt.tendsto.comp ht).liminf_eq.ge

def Lateral.Stationary (l : Lateral S) (P : Measure S) : Prop :=
  ∀ k, P.map (fun s => l.part k s univ) = P.map (fun s => l.part 0 s univ)

theorem Lateral.Stationary.moment (hs : l.Stationary P)
    (h : (∫⁻ s, l.part 0 s univ ^ (3/4:ℝ) ∂P) ≤ M) (k : ℕ) :
    (∫⁻ s, l.part k s univ ^ (3/4:ℝ) ∂P) ≤ M := by
  have hm : Measurable (fun x : ℝ≥0∞ => x ^ (3/4:ℝ)) := measurable_id.pow_const _
  have he := congrArg (fun μ => ∫⁻ x, x ^ (3/4:ℝ) ∂μ) (hs k)
  dsimp only at he
  rw [lintegral_map hm ((l.part k).measurable_coe MeasurableSet.univ),
    lintegral_map hm ((l.part 0).measurable_coe MeasurableSet.univ)] at he
  exact he.le.trans h

variable [IsProbabilityMeasure Q]
  {G : ℕ → S × T → LocalDual} {F : S × T → LocalDual}

theorem Paths.coupling (p : Paths T) (hp : p.Gaussian Q) (hM : M ≠ ∞)
    (ha : ∀ n, 1 ≤ c n) (hu : ∀ n, c n < 2) (hn : ∀ n, 16/7 ≤ (c n)^2)
    (ht : Tendsto c atTop (𝓝 2))
    (hs : ∀ n, (L n).Stationary P)
    (he : ∀ n, (∫⁻ s, (L n).part 0 s univ ^ (3/4:ℝ) ∂P) ≤ M)
    (hc : ∀ k, InProbability P (fun n => (L n).onBand k) (l.onBand k))
    (hz : ∀ n, ∀ᵐ y ∂P, ∃ k, (L n).part k y ≠ 0)
    (hz' : ∀ᵐ y ∂P, ∃ k, l.part k y ≠ 0)
    (hg : ∀ n, Measurable (G n)) (hf : Measurable F)
    (hf' : InProbability (P.prod Q) G F) :
    Bands.Coupling P Q M c (fun n => p.bands (L n) (c n)) (p.bands l 2) G F where
  budget := hM
  lower := ha
  upper := hu
  near := hn
  limit := ht
  estimate n := p.estimate _ _ hp ((hs n).moment (he n))
  endpoint := p.estimate _ _ hp (fun k =>
    lateral_endpoint (hc k) (fun n => (hs n).moment (he n) k))
  positive := hz
  nonzero := hz'
  field := hg
  critical := hf
  localField := hf'
  windows := p.windows_converge (fun n => zero_le_one.trans (ha n)) ht hc

end Radius
end DiskDet.TripleAction.Strip
