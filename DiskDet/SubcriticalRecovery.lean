import DiskDet.ModeCutoffLength
import DiskDet.HarmonicLocal
import DiskDet.DiskInsertionField
import DiskDet.SeriesReadback

/-! # Direct recovery of subcritical boundary length

Read the centered harmonic coefficients in the weak disk space, evaluate
the raw length functional there, and undo the perimeter normalization.
The same event and the same recovery map work for every positive perimeter.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.ModeChange.Subcritical
open Sobolev TranslationTail HarmonicMass DiskInsertions

namespace Raw

variable (d : Raw) (B : SmoothBasis)

/-- A Borel readout of the centered harmonic coefficients. -/
def read (h : H0) : Seq := (coordinates B h).1.2

theorem measurable_read : Measurable (read B) := (measurable_coordinates B).fst.snd

/-- The harmonic field as a Sobolev-valued measurable function. -/
def harmonicPart (x : Seq) : H0 := Readout.field id harmonicImage x

theorem measurable_harmonicPart : Measurable harmonicPart :=
  Readout.measurable_field id harmonicImage

theorem harmonic_eq {x : Seq} (hx : Summable (fun j => x j • planeMode j)) :
    harmonicPart x = observe (∑' j, x j • planeMode j) := by
  have hs := hx.hasSum.mapL observe
  simp only [map_smul] at hs
  exact hs.tendsto_sum_nat.limUnder_eq

theorem read_harmonic {x : Seq} (hx : Summable (fun j => x j • planeMode j)) :
    read B (harmonicPart x) = x := by
  have hzero : Tendsto (fun n => Readout.partialSum (bulk B.e) n (0 : Seq)) atTop
      (𝓝 (0 : H0)) := by simp [Readout.partialSum]
  have he : Readout.field id (bulk B.e) (0 : Seq) = 0 := hzero.limUnder_eq
  have ht := coordinates_series B 0 x 0 (by rw [he]; exact hzero) hx
  rw [he, zero_add, zero_smul, add_zero, ← harmonic_eq hx] at ht
  exact congrArg (fun p => p.1.2) ht

theorem affine_summable_ae (q β : ℝ) :
    ∀ᵐ x ∂Loops.coordinateLaw 1, Summable (fun j => affine q β x j • planeMode j) := by
  filter_upwards [gaussian_field_ae] with x hx
  have h := (hx.2.2.1.summable.const_smul q⁻¹).add (log_summable.const_smul (β / q))
  apply h.congr
  intro j
  rw [smul_smul, smul_smul, ← add_smul]
  rfl

/-- The coefficient realization is the standard Gaussian harmonic part
plus the logarithmic three-point insertion at the prescribed scales. -/
theorem affine_harmonic_ae (q β : ℝ) :
    ∀ᵐ x ∂Loops.coordinateLaw 1, harmonicPart (affine q β x) =
      q⁻¹ • observe (planeGaussian x) + (β / q) • logField := by
  filter_upwards [gaussian_field_ae] with x hx
  have hs : HasSum (fun j => affine q β x j • planeMode j)
      (q⁻¹ • planeGaussian x + (β / q) • logPlane) := by
    have h := (hx.2.2.1.const_smul q⁻¹).add (log_summable.hasSum.const_smul (β / q))
    convert h using 1
    funext j
    rw [smul_smul, smul_smul, ← add_smul]
    rfl
  rw [harmonic_eq hs.summable, hs.tsum_eq, map_add, map_smul, map_smul]
  rfl

theorem measurable_raw : Measurable d.raw := by
  apply Measure.measurable_of_measurable_coe
  intro t ht
  simp only [raw, Measure.smul_apply, smul_eq_mul]
  exact d.measurable_mass.ennreal_ofReal.mul ((length.measurable_coe ht).comp d.measurable_state)

/-- A recovery map on all of H⁻¹, with no dependence on the perimeter. -/
def recover (h : H0) : Measure Boundary := d.raw (read B h)

theorem measurable_recover : Measurable (d.recover B) :=
  d.measurable_raw.comp (measurable_read B)

def constant (s L : ℝ) (x : Seq) : ℝ := (Real.log L - Real.log (d.mass x)) / s

theorem cancel {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (x : Seq) :
    ENNReal.ofReal (Real.exp (-s * d.constant s L x)) •
      (ENNReal.ofReal L • length (d.state x)) = d.raw x := by
  rw [smul_smul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, constant,
    show -s * ((Real.log L - Real.log (d.mass x)) / s) =
      Real.log (d.mass x) - Real.log L by field_simp; ring,
    Real.exp_sub, Real.exp_log (d.pos x), Real.exp_log hL, div_mul_cancel₀ _ hL.ne']
  rfl

theorem read_law (q β r : ℝ) :
    ∀ᵐ w ∂d.law q β r, read B (harmonicPart w.1) = w.1 := by
  rw [law_from_standard]
  apply (ae_map_iff (d.measurable_state.comp
    (measurable_affine q β)).aemeasurable (measurableSet_eq_fun
      ((measurable_read B).comp (measurable_harmonicPart.comp measurable_fst)) measurable_fst)).mpr
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [affine_summable_ae q β] with x hx
  exact read_harmonic B hx


open MeasurableSpace in
private theorem determining :
    ∃ S : Set (Set Boundary), S.Countable ∧ IsPiSystem S ∧
      generateFrom S = (inferInstance : MeasurableSpace Boundary) := by
  classical
  let G := countableGeneratingSet Boundary
  letI : Countable G := countable_countableGeneratingSet.to_subtype
  let A : Finset G → Set Boundary := fun F => ⋂ i ∈ F, i.val
  refine ⟨Set.range A, Set.countable_range _, ?_, ?_⟩
  · rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ _
    refine ⟨s ∪ t, ?_⟩
    ext x
    simp only [A, Set.mem_iInter, Finset.mem_union, Set.mem_inter_iff]
    grind
  · apply le_antisymm
    · apply generateFrom_le
      rintro _ ⟨s,rfl⟩
      exact MeasurableSet.biInter s.countable_toSet
        (fun i _ => measurableSet_countableGeneratingSet i.property)
    · rw [← generateFrom_countableGeneratingSet (α := Boundary)]
      apply generateFrom_mono
      intro t ht
      exact ⟨{⟨t,ht⟩}, Finset.set_biInter_singleton _ (fun i : G => i.val)⟩

/-- On the actual pair law, the length component is the unit-length
functional of its coefficients. Use a countable determining family so
that all measurable sets are recovered on one event. -/
theorem length_law (q β r : ℝ) :
    ∀ᵐ w ∂d.law q β r, length (d.state w.1) = length w := by
  obtain ⟨S,hS,hpi,hgen⟩ := determining
  have he : ∀ᵐ w ∂d.law q β r, ∀ t ∈ S, length (d.state w.1) t = length w t := by
    refine (ae_ball_iff hS).mpr ?_
    intro t ht
    have hm : MeasurableSet t := hgen.le _ (MeasurableSpace.measurableSet_generateFrom ht)
    rw [law, joint]
    have hm' := length.measurable_coe hm
    apply (ae_map_iff d.measurable_state.aemeasurable (measurableSet_eq_fun'
      (hm'.comp (d.measurable_state.comp measurable_fst)) hm')).mpr
    exact Filter.Eventually.of_forall fun _ => rfl
  filter_upwards [he] with w hw
  refine Measure.ext_of_generateFrom_of_cover (T := {Set.univ}) hgen.symm
    (Set.countable_singleton _) hpi (by simp) (fun _ _ => measure_ne_top _ _) ?_ ?_
  · rintro _ ⟨⟩ t ht
    simpa only [Set.inter_univ] using hw t ht
  · rintro _ ⟨⟩
    simp

/-- Direct subcritical recovery on the biased joint law, without a
translation-law assumption. The sole random inputs are the shifted
Gaussian sequence and the measurable raw length functional. -/
theorem recovery {q β : ℝ} (hq : 0 < q) (hβ : 0 < β) (r : ℝ) :
    ∀ᵐ w ∂d.law q β r, ∀ L : ℝ, 0 < L →
        d.recover B (harmonicPart w.1) =
          ENNReal.ofReal (Real.exp (-(speed q β) *
            ((Real.log L - Real.log (d.mass w.1)) / speed q β))) •
            (ENNReal.ofReal L • length w) := by
  filter_upwards [d.read_law B q β r, d.length_law q β r] with w hw hl
  intro L hL
  rw [recover, hw, ← hl]
  exact (d.cancel (s := speed q β) (by unfold speed; positivity) hL w.1).symm

theorem recovery_mass (h : H0) :
    d.recover B h Set.univ = ENNReal.ofReal (d.mass (read B h)) := by
  simp [recover, raw, Measure.smul_apply]

/-- Proposition 4.11 in the subcritical three-point chart under the raw
length representation. The integrable mass moment gives a probability
law. The Borel map has positive finite mass for every input field. -/
theorem subcritical_recovery {q β r : ℝ} (hq : 0 < q) (hβ : 0 < β)
    (hi : Integrable (fun x => d.mass x ^ r) (base q β)) :
    IsProbabilityMeasure (d.law q β r) ∧
    ∃ R : H0 → Measure Boundary, Measurable R ∧
      (∀ h, 0 < R h Set.univ ∧ R h Set.univ < ⊤) ∧
      ∀ᵐ w ∂d.law q β r, ∀ L : ℝ, 0 < L →
        R (harmonicPart w.1) =
          ENNReal.ofReal (Real.exp (-(speed q β) *
            ((Real.log L - Real.log (d.mass w.1)) / speed q β))) •
            (ENNReal.ofReal L • length w) := by
  obtain ⟨B⟩ := has_smooth_basis
  refine ⟨d.law_probability hi, d.recover B, d.measurable_recover B, ?_, ?_⟩
  · intro h
    rw [d.recovery_mass B]
    exact ⟨ENNReal.ofReal_pos.mpr (d.pos _), ENNReal.ofReal_lt_top⟩
  · exact d.recovery B hq hβ r

end Raw
end DiskDet.ModeChange.Subcritical
