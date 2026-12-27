import DiskDet.RetainedSource

/-! # Keeping the critical source record when the new boundary charge is subcritical -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
noncomputable section
namespace DiskDet.Sobolev.Change

open ModeChange ModeChange.TranslationTail Chart.Barrier
open Chart.Barrier.Shift
attribute [local instance] boundarySecondCountable boundaryBorel

namespace Retained
open SequenceLaw Gaussian Translation

open ThreePoint Forecast Subcritical
variable (B : SmoothBasis) {P : Measure State} [IsProbabilityMeasure P]
    {a b : Charges} {ζ : ℂ} {r : ℝ} (hb : b.β ∈ Ioo (0:ℝ) 2)
    {det : (ℂ → ℝ) → ℝ} (hdet : PolyakovAlvarez det)
    (d : Admissible P a ζ r) (hrb : b.r = boundaryCharge b.β)

def Recorded (B : SmoothBasis) (det : (ℂ → ℝ) → ℝ) (ζ : ℂ)
    (a b : Charges) (P : Measure State) (r : ℝ) (hb : b.β ∈ Ioo (0:ℝ) 2) : Prop :=
  ∃ p : ℕ × ℕ → ProbabilityMeasure Output,
    (∀ i, (p i).toMeasure = jointWeight B det ζ a b P r hb i) ∧
    Tendsto (fieldLaw ∘ p) atTop (𝓝 (radialTarget B b hb)) ∧
    ∀ i : ℕ → ℕ × ℕ, Tendsto i atTop atTop →
      IsTightMeasureSet (range fun k => (p (i k)).toMeasure) ∧
      (∃ μ, ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (fun k => p (i (s k))) atTop (𝓝 μ)) ∧
      ∀ μ : ProbabilityMeasure Output, Tendsto (p ∘ i) atTop (𝓝 μ) →
        fieldLaw μ = radialTarget B b hb ∧
        μ.toMeasure.MutuallySingular ((radialTarget B b hb).toMeasure.map (keep B hb))

include hdet d hrb in
theorem from_record (hs : rate a ≠ rate b) : Recorded B det ζ a b P r hb := by
  obtain ⟨p,hp,ht⟩ := jointWeight_limit B hb hdet d hrb
  refine ⟨p,hp,ht,fun i hi => ?_⟩
  have h : Tendsto (fieldLaw ∘ (p ∘ i)) atTop (𝓝 (radialTarget B b hb)) := ht.comp hi
  refine ⟨tight h,exists_limit h,fun μ hl => ?_⟩
  have hf := first_limit h hl
  refine ⟨hf,?_⟩
  let e := radial_admissible hb hrb d.hζ
  have hμ := joint_dom d e B hi (fun k => (hp _).trans (jointWeight_eq B hb hdet d hrb (i k))) hl
  have hν (τ : ℝ) : ((radialTarget B b hb).toMeasure.map (keep B hb)).map (turn (rate b) τ) ≪
      (radialTarget B b hb).toMeasure.map (keep B hb) := by
    rw [target_eq]
    exact target_ac e B τ
  exact graph_singular (fun w => (keep B hb w).2) (keep_meas B hb).snd hs
    (congrArg ProbabilityMeasure.toMeasure hf) (target_full B hb) hμ hν

variable {β : ℕ → ℝ} (h : ∀ n, β n ∈ Ioo (0:ℝ) 2) {ρ : ProbabilityMeasure Record}
    (hl : Tendsto β atTop (𝓝 2)) (hc : Tendsto (fun n => radialRecord (h n)) atTop (𝓝 ρ))
    (hβ : a.β = 2) (ha : a.r = 2) (hζ : IsPrimitiveRoot ζ 3)

include h hl hc hβ ha hrb hζ in
/-- The source is any radial cluster at two. No uniqueness or critical
boundary reconstruction is needed in the source. -/
theorem critical_source : Recorded B energyDet ζ a b ρ.toMeasure (-1) hb := by
  apply from_record B hb energyDet_formula (cluster_admissible h hl hc hβ ha hζ) hrb
  have hpos : 0 < a.β := by rw [hβ]; norm_num
  have hr : a.r = boundaryCharge a.β := by norm_num [ha,hβ,boundaryCharge]
  rw [rate,rate,hr,hrb,speed_eq hpos,speed_eq hb.1]
  exact UnmodifiedBoundary.different_speeds hpos hb.1 (by rw [hβ]; exact hb.2.ne')

end Retained

end DiskDet.Sobolev.Change

