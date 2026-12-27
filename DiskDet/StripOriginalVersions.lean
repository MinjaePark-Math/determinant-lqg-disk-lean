import DiskDet.StripOriginalGlue

/-! Independence of the joint disk law from the version of the locally defined length. -/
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

namespace Fixed
open Semicircle Real DiameterGreen DiameterGreen.Grid DiameterGreen.Sampling
variable (A : SmoothBasis) {a b r s : ℝ}
local notation "B" => BoundaryPoint
local notation "Ω" => FreeSample

open FullField

namespace Reconstruct

namespace Original

open FunctionField HarmonicMass

abbrev BoundaryLaw := Ω × Motion → Measure B

def realize (a : ℝ) (K : ℝ≥0∞) (μ : BoundaryLaw) (x : Ω × Motion) : Pair :=
  (directField A a x.1 x.2,clip (K • μ x))

def withLength (a : ℝ) (P : ProbabilityMeasure Motion) (K : ℝ≥0∞) (μ : BoundaryLaw)
    (hm : Measurable (realize A a K μ)) : ProbabilityMeasure Pair :=
  ⟨(freeSource.prod P.toMeasure).map (realize A a K μ),Measure.isProbabilityMeasure_map
    hm.aemeasurable⟩

theorem version (ha : 0 < a) (P : ProbabilityMeasure Motion) (D : Source)
    {K : ℝ≥0∞} {μ : BoundaryLaw} (hm : Measurable (realize A a K μ))
    (he : ∀ᵐ g ∂P.toMeasure, ∀ᵐ ω ∂freeSource, K • μ (ω,g) = directLength A a D ω g) :
    withLength A a P K μ hm = raw A ha D P := by
  apply Subtype.ext
  apply Measure.map_congr
  letI : T2Space Perimeter := inferInstanceAs (T2Space (FiniteMeasure BoundaryPoint))
  have hs : MeasurableSet {x : Motion × Ω |
      realize A a K μ x.swap = direct A a D x.swap} :=
    isClosed_diagonal.measurableSet.preimage
      ((hm.comp measurable_swap).prodMk ((direct_meas A ha D).comp measurable_swap))
  have h : ∀ᵐ x ∂P.toMeasure.prod freeSource,
      realize A a K μ x.swap = direct A a D x.swap := by
    apply (Measure.ae_prod_iff_ae_ae hs).mpr
    filter_upwards [he] with g hg
    filter_upwards [hg] with ω hω
    exact Prod.ext rfl (congrArg clip hω)
  exact (Measure.measurePreserving_swap (μ := freeSource) (ν := P.toMeasure)
    ).quasiMeasurePreserving.ae h

def scale (a : ℝ) := ENNReal.ofReal (1 / (2 * (2-a)))

def LowChaos (a : ℝ) (g : Motion) (μ : BoundaryLaw) : Prop :=
  ∀ v : ℕ → ℝ, (∀ n, 0 < v n) → Tendsto v atTop (𝓝[>] 0) →
    LocalChaos (fun k n ω => changed A a (arcLength A a (v n) ω) ω g k) (fun ω => μ (ω,g))

def HighChaos (g : Motion) (μ : BoundaryLaw) : Prop :=
  ∀ (c : ℕ → ℝ) (hc : ∀ n, c n ∈ Ioo (0:ℝ) 2), Tendsto c atTop (𝓝 2) →
    LocalChaos (fun k n ω => changed A (c n) ((low (hc n)).value ω) ω g k) (fun ω => μ (ω,g))

theorem low_version (ha : a ∈ Ioo (0:ℝ) 2) (P : ProbabilityMeasure Motion)
    {μ : BoundaryLaw} (hm : Measurable (realize A a (scale a) μ))
    (h : ∀ᵐ g ∂P.toMeasure, LowChaos A a g μ) :
    withLength A a P (scale a) μ hm = raw A ha.1 (low ha) P := by
  apply version
  filter_upwards [h] with g hg
  let v := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hv : ∀ n, 0 < v n := by intro n; unfold v; positivity
  have ht : Tendsto v atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall hv⟩
  filter_upwards [unique (hg v hv ht) (chaos_low A ha hv ht g)] with ω hω
  exact (congrArg (fun m : Measure B => scale a • m) hω).trans (scaled A ha ω g).symm

theorem high_version (P : ProbabilityMeasure Motion)
    {μ : BoundaryLaw} (hm : Measurable (realize A 2 1 μ))
    (h : ∀ᵐ g ∂P.toMeasure, HighChaos A g μ) :
    withLength A 2 P 1 μ hm = raw A (by norm_num : (0:ℝ) < 2) high P := by
  apply version
  filter_upwards [h] with g hg
  let c := fun n : ℕ => 2 - 1 / ((n:ℝ)+1)
  have hc : ∀ n, c n ∈ Ioo (0:ℝ) 2 := by
    intro n
    have hl : 1 / ((n:ℝ)+1) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; simp
    exact ⟨by dsimp [c]; linarith,sub_lt_self _ (by positivity)⟩
  have ht : Tendsto c atTop (𝓝 2) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (2:ℝ))).sub
      tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [unique (hg c hc ht) (chaos_high A hc ht g)] with ω hω
  rw [one_smul]
  exact hω

end Original
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
