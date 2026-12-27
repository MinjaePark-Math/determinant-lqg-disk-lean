import DiskDet.StripMovingMarkedEmbedding

/-! Mode translations, densities and conditional bounds for the identified harmonic law. -/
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

open SubcriticalRadial ModeChange.Subcritical
open HarmonicMass Gaussian Translation ModeChange.TranslationTail

def paperModes := modesLaw a (harmonicFamily A ha)

theorem paperModes_eq : paperModes A ha = familyModes A ha := by
  unfold paperModes harmonicFamily familyModes
  exact Palm.ignore_center _ _

theorem translation :
    TranslationTail.Formula (paperModes A ha).toMeasure
      (MobiusChart.second target) (boundaryCharge a) (ModeChange.speed (boundaryCharge a) a)
      (4/a^2-2) := by
  rw [paperModes_eq]
  exact family_translation A ha

theorem projected_density (M : ℕ) :
    let q := boundaryCharge a
    let μ := (paperModes A ha).toMeasure
    let s := ModeChange.speed q a
    let r := 4/a^2-2
    let Z := expectedPower (K := 2*M) μ s r
    (∀ v, Integrable (fun w : TranslationTail.State => perimeterPower s r
      (w, v - firstModes (2*M) w.1)) μ) ∧
    Measurable Z ∧ (∀ v, 0 < Z v) ∧
    μ.map (fun w => firstModes (2*M) w.1) =
      (modes q (ModeChange.center q a : Vec (2*M))).withDensity (fun v => ENNReal.ofReal (Z v)) ∧
    ∀ v u, |Real.log (Z (v + u)) - Real.log (Z v)| ≤ |r| * s * boundaryNorm u := by
  simpa only [paperModes_eq] using family_projection A ha M

theorem high_mode {j M n : ℕ} (hjn : j / 2 + 1 = n) (hMn : M < n) :
    let q := boundaryCharge a
    let μ := (paperModes A ha).toMeasure
    let ξ := fun w => pairing (projection coeff n w) (mode j)
    Integrable (fun w => Real.cosh (ξ w)) μ ∧
    ∀ᵐ w ∂μ, μ[fun v => Real.cosh (ξ v) |
        MeasurableSpace.comap (projection coeff M) inferInstance] w ≤
      Real.exp ((1/2 + Real.sqrt 2 * ModeChange.speed q a * (3 + |4/a^2-2|)) / q^2) := by
  simpa only [paperModes_eq] using family_cosh A ha hjn hMn

theorem tail_bound (M : ℕ) :
    let q := boundaryCharge a
    let μ := (paperModes A ha).toMeasure
    let H := fun w => ∑' j, coeff j w • planeMode j
    (∀ᵐ w ∂μ, HasSum (fun j => coeff j w • planeMode j) (H w)) ∧
    Integrable (fun w => ‖H w - ∑ j ∈ Finset.range (2*M), coeff j w • planeMode j‖ ^ 2) μ ∧
    ∀ᵐ w ∂μ,
      μ[fun v => ‖H v - ∑ j ∈ Finset.range (2*M), coeff j v • planeMode j‖ ^ 2 |
          MeasurableSpace.comap (projection coeff M) inferInstance] w ≤
        4 * Real.pi * Real.exp (momentCost q (ModeChange.speed q a) (4/a^2-2)) / (M + 1) := by
  simpa only [paperModes_eq] using family_tail A ha M

variable {β : ℕ → ℝ} (hp : ∀ i, 0 < β i)
  (hs : ∀ i, β i < 2) (ht : Tendsto β atTop (𝓝 2))

include ht in
theorem density_limit (M : ℕ) :
    TendstoLocallyUniformly
      (fun i => expectedPower (K := 2*M)
        (paperModes A (show β i ∈ Ioc (0:ℝ) 2 from ⟨hp i,(hs i).le⟩)).toMeasure
        (ModeChange.speed (boundaryCharge (β i)) (β i)) (4 / (β i)^2 - 2))
      (expectedPower (paperModes A (show (2:ℝ) ∈ Ioc (0:ℝ) 2 from
        ⟨two_pos,le_rfl⟩)).toMeasure 2 (-1)) atTop := by
  simpa only [paperModes_eq] using family_Z_limit A hp hs ht M

end DiskDet.TripleAction.Paper
