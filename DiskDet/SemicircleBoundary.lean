import DiskDet.SemicircleNormalized

/-! # Boundary length from the centered harmonic field

The candidate limit is defined for subcritical parameters. Its origin
as a limit of the full semicircle averages is proved here for a² < 2.
-/
open MeasureTheory Real Filter Topology Set
open scoped ENNReal
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.Chart UniformEmbedding
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => FreeSample
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

open Barrier ModeChange.Subcritical PerimeterDimension
open scoped NNReal
local notation "M" => FiniteMeasure Boundary
variable (B : SmoothBasis) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 2)

def fromHarmonic (B : SmoothBasis) (ha : a ∈ Ioo (0:ℝ) 2) (h : H0) : M :=
  stretch a 0 • Shift.circle ha (Raw.read B h)

theorem fromHarmonic_meas :
    Measurable (fun h => (fromHarmonic B ha h : Measure Boundary)) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  change Measurable (fun h =>
    (stretch a 0 • (Shift.circle ha (Raw.read B h) : Measure Boundary)) s)
  simp only [Measure.smul_apply]
  exact measurable_const.smul ((Measure.measurable_coe hs).comp
    ((Shift.circle_meas ha).comp (Raw.measurable_read B)))

theorem length_from_harmonic :
    ∀ᵐ ω ∂freeSource, lengthLimit ha ω = fromHarmonic B ha (freeHarmonic ω) := by
  have h : ∀ᵐ x ∂Pstd, Raw.read B (harmonicDistribution x) = x := by
    filter_upwards [harmonicDistribution_ae,harmonic_read B] with x hx he
    rw [hx]
    exact he
  have hm : MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd :=
    measurePreserving_snd
  filter_upwards [hm.quasiMeasurePreserving.ae h] with ω hω
  rw [fromHarmonic,freeHarmonic,hω]
  rfl

theorem arcLength_harmonic (ha' : a^2 < 2) {v : ℕ → ℝ}
    (hv : ∀ n, 0 < v n) (ht : Tendsto v atTop (𝓝[>] 0)) :
    CriticalLength.InProbability freeSource (fun n => arcLength B a (v n))
      (fun ω => fromHarmonic B ha (freeHarmonic ω)) := by
  intro u hu
  obtain ⟨s,hs,h⟩ := arcLength_weak B ha ha' hv ht u hu
  refine ⟨s,hs,?_⟩
  filter_upwards [h,length_from_harmonic B ha] with ω hω he
  rw [← he]
  exact hω

theorem unit_scale {c : ℝ≥0} (hc : 0 < c) (μ : Measure Boundary) :
    unit ((c : ℝ≥0∞) • μ) = unit μ := by
  have hn := ENNReal.coe_ne_zero.mpr hc.ne'
  rw [unit,Measure.smul_apply,smul_eq_mul,smul_smul,
    ENNReal.mul_inv (.inl hn) (.inl ENNReal.coe_ne_top),mul_right_comm,
    ENNReal.inv_mul_cancel hn ENNReal.coe_ne_top,one_mul,unit]

theorem radial_properties :
    ∀ᵐ ω ∂freeSource, (radialCircle ha ω : Measure Boundary).support = univ ∧
      NoAtoms (radialCircle ha ω : Measure Boundary) ∧
      fullMassDimension (radialCircle ha ω : Measure Boundary) = ENNReal.ofReal (1-a^2/4) := by
  obtain ⟨s,hs,hl⟩ := Shift.circle_subseq ha
  have hd := Thick.exact_dimension ha.1 ha.2 hs.tendsto_atTop
    (Shift.circle_meas ha) hl (Shift.circle_support ha)
  have hn := no_atoms_of_weak_limit ha.1 ha.2 hs.tendsto_atTop hl
  have hm : MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd :=
    measurePreserving_snd
  exact hm.quasiMeasurePreserving.ae ((Shift.circle_support ha).and (hn.and hd))

theorem length_properties :
    ∀ᵐ ω ∂freeSource, (lengthLimit ha ω : Measure Boundary).support = univ ∧
      NoAtoms (lengthLimit ha ω : Measure Boundary) ∧
      unit (lengthLimit ha ω) = unit (radialCircle ha ω) ∧
      IsProbabilityMeasure (unit (lengthLimit ha ω)) ∧
      fullMassDimension (unit (lengthLimit ha ω)) = ENNReal.ofReal (1-a^2/4) := by
  filter_upwards [radial_properties ha] with ω h
  have hu : unit (lengthLimit ha ω) = unit (radialCircle ha ω) :=
    unit_scale (stretch_pos a 0) (radialCircle ha ω)
  have hs : (lengthLimit ha ω : Measure Boundary).support = univ := by
    rw [← unit_support,hu,unit_support,h.1]
  have hn : NoAtoms (lengthLimit ha ω : Measure Boundary) := by
    letI := h.2.1
    change NoAtoms ((↑(stretch a 0) : ℝ≥0∞) • (radialCircle ha ω : Measure Boundary))
    exact ⟨fun z => Measure.smul_absolutelyContinuous (measure_singleton z)⟩
  refine ⟨hs,hn,hu,unit_prob _ hs,?_⟩
  rw [hu,unit_dim,h.2.2]

/-- Lemma A.2 in the second-moment range, with the semicircle limit,
the normalization, the dimension and support on the same probability space. -/
theorem boundary_chaos_l2_range (ha' : a^2 < 2) :
    (∀ v : ℕ → ℝ, (∀ n, 0 < v n) → Tendsto v atTop (𝓝[>] 0) →
      CriticalLength.InProbability freeSource (fun n => arcLength B a (v n)) (lengthLimit ha)) ∧
    (∀ᵐ ω ∂freeSource,
      unit (lengthLimit ha ω) = unit (Shift.circle ha ω.2) ∧
      fullMassDimension (unit (Shift.circle ha ω.2)) = ENNReal.ofReal (1-a^2/4) ∧
      (Shift.circle ha ω.2 : Measure Boundary).support = univ) := by
  refine ⟨fun _ hv ht => arcLength_weak B ha ha' hv ht,?_⟩
  filter_upwards [length_properties ha,radial_properties ha] with ω h k
  exact ⟨h.2.2.1,(unit_dim _).trans k.2.2,k.1⟩

end DiskDet.Semicircle
end
