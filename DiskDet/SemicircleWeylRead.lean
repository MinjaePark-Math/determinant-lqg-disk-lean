import DiskDet.SemicircleBiasedSplit

/-! # Read the centered Weyl harmonic field at all positive perimeters
The Dirichlet projection removes the bulk on a single full-probability event,
independently of the two scales. The remaining constant is read in the
Sobolev coordinates of the disk. -/
open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.Chart Sobolev.Change Barrier DiskInsertions
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => FreeSample
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 120000

open ModeChange.Subcritical HarmonicMass UniformEmbedding
variable {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 2) (B : SmoothBasis)

open ModeChange (boundaryCharge speed)

theorem bulk_all_scales :
    ∀ᵐ ω ∂tiltedSource ha, ∀ (r : ℝ) (h : H0), WeakHarmonic h →
      extractHarmonic B.e (h + r • freeBulk B ω) = h := by
  have ht := (projection_recovery B.e B.ortho 1 (tilted_bulk ha B)
    (H := fun _ => 0) (ae_of_all _ fun _ => (weakHarmonic_iff _).mpr
      (fun _ => map_zero _))).1
  filter_upwards [ht] with ω hω r h hh
  simp only [one_smul,add_zero] at hω
  have hp (n) : projection B.e n (h + r • freeBulk B ω) =
      r • projection B.e n (freeBulk B ω) := by
    rw [add_comm,projection_add_harmonic _ _ _ hh]
    simp only [projection,coords,FixedBoundary.coefficients,Readout.partialSum,
      map_smul,smul_eq_mul,Finset.smul_sum,smul_smul]
  have he : Tendsto (fun n => projection B.e n (h + r • freeBulk B ω)) atTop
      (𝓝 (r • freeBulk B ω)) := by
    simp_rw [hp]
    exact hω.const_smul r
  have hb : Readout.field id (bulk B.e) (coords B.e (h + r • freeBulk B ω)) =
      r • freeBulk B ω := he.limUnder_eq
  rw [extractHarmonic,hb,add_sub_cancel_right]

def weylConstant (L : ℝ≥0) (ω : Ω) :=
  (2/a * (log L - log (perimeter ha ω).toReal)) / boundaryCharge a

def weylHarmonic (p : ℝ) (L : ℝ≥0) (ω : Ω) :=
  extractHarmonic B.e (produce ha B L p ω).1

def removeMean (h : H0) := h - (coordinates B h).2 • oneImage

theorem removeMean_meas : Measurable (removeMean B) :=
  measurable_id.sub ((measurable_coordinates B).snd.smul measurable_const)

theorem harmonic_coordinates {x : ℕ → ℝ}
    (hx : Summable (fun j => x j • planeMode j)) (c : ℝ) :
    coordinates B (Raw.harmonicPart x + c • oneImage) = ((0,x),c) := by
  have hzero : Tendsto (fun n => Readout.partialSum (bulk B.e) n (0 : ℕ → ℝ)) atTop
      (𝓝 (0 : H0)) := by simp [Readout.partialSum]
  have he : Readout.field id (bulk B.e) (0 : ℕ → ℝ) = 0 := hzero.limUnder_eq
  have ht := coordinates_series B 0 x c (by rw [he]; exact hzero) hx
  rw [he,zero_add,← Raw.harmonic_eq hx] at ht
  exact ht

theorem weylHarmonic_exact :
    ∀ᵐ ω ∂tiltedSource ha, ∀ p L,
      weylHarmonic ha B p L ω = Raw.harmonicPart (ThreePoint.draw ha ω.2).1 +
        weylConstant ha L ω • oneImage := by
  have hp : MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ)) (tiltedSource ha)
      (ThreePoint.source ha) := by rw [tiltedSource_product]; exact measurePreserving_snd
  filter_upwards [bulk_all_scales ha B,markedPair_exact ha,markedPair_harmonic ha,
    hp.quasiMeasurePreserving.ae (ThreePoint.sample_harmonic ha)] with ω h k hk he p L
  have hh : WeakHarmonic (background a L (markedPair ha ω)).1 :=
    (hk.add (weakHarmonic_one.smul _)).smul _
  change extractHarmonic B.e ((background a L (markedPair ha ω)).1 + (1/p) • freeBulk B ω) = _
  rw [h _ _ hh]
  have hq := (radial_charge_pos ha).ne'
  simp only [background,k.1,freeHarmonic,← he,weylConstant,smul_sub,smul_add,smul_smul,
    one_div,inv_mul_cancel₀ hq,one_smul]
  rw [sub_add_eq_add_sub,add_sub_assoc,← sub_smul]
  congr 2
  ring

theorem weyl_coordinates :
    ∀ᵐ ω ∂tiltedSource ha, ∀ p L,
      (coordinates B (weylHarmonic ha B p L ω)).2 = weylConstant ha L ω ∧
      removeMean B (weylHarmonic ha B p L ω) = Raw.harmonicPart (ThreePoint.draw ha ω.2).1 := by
  have hp : MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ)) (tiltedSource ha)
      (ThreePoint.source ha) := by rw [tiltedSource_product]; exact measurePreserving_snd
  have hs : ∀ᵐ x ∂ThreePoint.source ha,
      Summable (fun j => (ThreePoint.draw ha x).1 j • planeMode j) :=
    (ThreePoint.source_ac ha).ae_le (Raw.affine_summable_ae (boundaryCharge a) a)
  filter_upwards [weylHarmonic_exact ha B,hp.quasiMeasurePreserving.ae hs] with ω h hx p L
  rw [removeMean,h,harmonic_coordinates B hx]
  exact ⟨rfl,add_sub_cancel_right _ _⟩


end DiskDet.Semicircle
end
