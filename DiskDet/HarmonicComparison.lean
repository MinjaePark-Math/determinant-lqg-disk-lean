import DiskDet.SupercriticalMarks

/-! # Diffuseness follows from an unmarked harmonic comparison

An atom survives a Möbius change of chart and a positive change of length.
Testing the unmarked formula against this event removes a separate
diffuseness hypothesis from the comparison with the radial family.
-/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction
open Sobolev ModeChange MobiusChart CriticalLocalization PerimeterDraw NearCritical
open UniformEmbedding SequenceLaw TwoCharge
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

namespace AtomTest

private theorem unpush (p q : Triple) (v : Perimeter)
    (h : NoAtoms (finite (push p q v)).toMeasure) : NoAtoms (finite v).toMeasure := by
  constructor
  intro x
  have he := h.measure_singleton (circle p q x)
  change ((finite v).toMeasure.map (circle p q)) {circle p q x} = 0 at he
  rw [Measure.map_apply (continuous_circle _ _).measurable (measurableSet_singleton _)] at he
  exact measure_mono_null (singleton_subset_iff.mpr (show x ∈ circle p q ⁻¹' {circle p q x} from rfl)) he

theorem push_iff (p q : Triple) (v : Perimeter) :
    NoAtoms (finite (push p q v)).toMeasure ↔ NoAtoms (finite v).toMeasure := by
  refine ⟨unpush p q v,fun h => unpush q p _ ?_⟩
  rw [push_chain,push_id]
  exact h

def bad : Set Chart := {z | NoAtoms z.2.toMeasure}ᶜ

theorem bad_meas : MeasurableSet bad := Palm.diffuse_meas.compl

def test (x : Pair) : ℝ≥0∞ :=
  bad.indicator (fun _ => 1) (0,(finite x.2).normalize)

theorem test_meas : Measurable test :=
  (measurable_const.indicator bad_meas).comp (measurable_const.prodMk
    (measurable_normalize (show Continuous (fun x : Pair => finite x.2) from continuous_snd)))

theorem evaluate (t g : Triple) (β : ℝ) {L : ℝ} (hl : 0 < L) (z : Chart) :
    test (viewPair t (fieldView (weyl t)) (putLength L (coefficients β L,z)) g) =
      bad.indicator (fun _ => 1) z := by
  let v := (finite (push g t (asPerimeter z.2))).normalize
  have hv : v.toFiniteMeasure = finite (push g t (asPerimeter z.2)) := unit_push g t z.2
  have hn : (finite (push g t (dilate L.toNNReal (asPerimeter z.2)))).normalize = v := by
    rw [push_dilate]
    change (L.toNNReal • finite (push g t (asPerimeter z.2))).normalize = v
    rw [← hv,scaled_unit v (Real.toNNReal_pos.mpr hl)]
  have hi : NoAtoms v.toMeasure ↔ NoAtoms z.2.toMeasure := by
    change NoAtoms v.toFiniteMeasure.toMeasure ↔ _
    rw [hv,push_iff]
    rfl
  change bad.indicator (fun _ => 1)
    (0,(finite (push g t (dilate L.toNNReal (asPerimeter z.2)))).normalize) = _
  rw [hn]
  have hi' : (0,v) ∈ bad ↔ z ∈ bad := not_congr hi
  by_cases hz : z ∈ bad
  · rw [indicator_of_mem (hi'.mpr hz),indicator_of_mem hz]
  · rw [indicator_of_notMem (mt hi'.mp hz),indicator_of_notMem hz]

theorem unmarked_mass (t : Triple) (β C d : ℝ) (ρ : ProbabilityMeasure Chart)
    {μ : Measure Pair} (he : Unmarked t (fieldView (weyl t)) (disksAt β ρ) μ C d) :
    (∫⁻ x, test x ∂μ) =
      ρ.toMeasure bad * imageHaar t univ * perimeterLaw C d univ := by
  have hu : Measurable (fun z : Pair × Triple => test (viewPair t (fieldView (weyl t)) z.1 z.2)) :=
    test_meas.comp (view_meas t (fieldView_meas (weyl_meas t)))
  have hp : ∀ᵐ L ∂perimeterLaw C d, 0 < L :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  rw [he _ test_meas,← lintegral_const]
  apply lintegral_congr_ae
  filter_upwards [hp] with L hl
  rw [disksAt,atLength_eval,lintegral_map hu.lintegral_prod_right' (put_meas β L)]
  simp_rw [evaluate t _ β hl,lintegral_const]
  rw [lintegral_mul_const _ (measurable_const.indicator bad_meas)]
  exact congrArg (· * imageHaar t univ) (lintegral_indicator_one (μ := ρ.toMeasure) bad_meas)

theorem diffuse_of_unmarked (t : Triple) (β d : ℝ) {C D : ℝ} (hc : 0 < C)
    (ρ ν : ProbabilityMeasure Chart) {μ : Measure Pair}
    (he : Unmarked t (fieldView (weyl t)) (disksAt β ρ) μ C d)
    (he' : Unmarked t (fieldView (weyl t)) (disksAt β ν) μ D d)
    (hd : ∀ᵐ z ∂ν.toMeasure, NoAtoms z.2.toMeasure) :
    ∀ᵐ z ∂ρ.toMeasure, NoAtoms z.2.toMeasure := by
  have hv : perimeterLaw C d univ ≠ 0 := by
    have h : volume.restrict (Ioi (0:ℝ)) ≪ perimeterLaw C d :=
      withDensity_absolutelyContinuous' (by fun_prop)
        ((ae_restrict_mem measurableSet_Ioi).mono fun x hx =>
          (ENNReal.ofReal_pos.mpr (mul_pos hc (Real.rpow_pos_of_pos hx _))).ne')
    intro hu
    have h0 := h hu
    rw [Measure.restrict_apply_univ,Real.volume_Ioi] at h0
    exact ENNReal.top_ne_zero h0
  have hz : ν.toMeasure bad = 0 := hd
  have h := (unmarked_mass t β C d ρ he).symm.trans (unmarked_mass t β D d ν he')
  rw [hz,zero_mul,zero_mul] at h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hv)).resolve_right
    (NeZero.ne (imageHaar t univ))

end AtomTest

namespace Palm.MarkLimit.Block

/-- Only the candidate's unmarked harmonic identity is needed. No bulk
field or assumptions about its marks occur in the comparison hypothesis. -/
theorem identify_from_harmonic (A : SmoothBasis) {a C : ℝ} (ha : a ∈ Ioc (0:ℝ) 2)
    (hc : 0 < C) {ρ : ProbabilityMeasure Chart}
    (he : Unmarked target (fieldView (weyl target)) (disksAt a ρ)
      (((constantLaw (boundaryCharge a)).prod (SequenceLaw.source (boundaryCharge a))).map
        (readPair (lengthFamily A ha))) C (2 + 4/a^2)) :
    C = constantFamily A ha ∧ representative target (weyl_meas target) a ρ = unitFamily A ha := by
  have hJ := lengthFamily_meas A ha
  have hh := family_harmonic A ha
  have hm := (family_law A ha).1
  have hu := ordinary_harmonic target A one_pos ha.1 hh hJ (forget_marks hm A A 1 one_pos)
  have hd := AtomTest.diffuse_of_unmarked target _ _ hc _ _ he hu (family_diffuse A ha)
  exact chart_unique target ha.1 hc (family_positive A ha)
    ((subcritical_product target ha.1 hd hJ he).symm.trans
      (marked_harmonic_records target A ha.1 hh hJ hm))

/-- A harmonic comparison in the original embedding suffices along
the sequence. Convergence is asserted here in the *selected* chart. -/
theorem harmonic_chart_passage (A : SmoothBasis) {a C : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hs : ∀ n, a n < 2) (ht : Tendsto a atTop (𝓝 2))
    (hc : ∀ n, 0 < C n) {ρ : ℕ → ProbabilityMeasure Chart}
    (he : ∀ n, Unmarked target (fieldView (weyl target)) (disksAt (a n) (ρ n))
      (((constantLaw (boundaryCharge (a n))).prod (SequenceLaw.source (boundaryCharge (a n)))).map
        (readPair (radialJ (ha n) (hs n)))) (C n) (2 + 4/(a n)^2)) :
    Tendsto (fun n => combined A localCode (centered (a n) (criticalScale (a n))
      (representative target (weyl_meas target) (a n) (ρ n)))) atTop
      (𝓝 (combined A localCode (criticalChart A))) := by
  have eq (n : ℕ) : representative target (weyl_meas target) (a n) (ρ n) =
      radialChart (ha n) (hs n) := by
    have hn : a n ∈ Ioc (0:ℝ) 2 := ⟨ha n,(hs n).le⟩
    have hx := identify_from_harmonic A hn (hc n) (ρ := ρ n)
      (by simpa only [lengthFamily,dif_pos (hs n)] using he n)
    simpa only [unitFamily,dif_pos (hs n)] using hx.2
  simp_rw [eq]
  exact combined_passage A ha hs ht A

/-- The extra Gaussian and the two original marks can be included
before re-embedding. Only the unmarked harmonic part needs comparison. -/
theorem supercritical_from_harmonic (A : SmoothBasis) {C : ℝ} (hc : 0 < C)
    {ρ : ProbabilityMeasure Chart} (σ : ProbabilityMeasure ExtraField.TwoMarked)
    (hσ : ExtraField.forgetTwo σ = combined A localCode ρ)
    (he : Unmarked target (fieldView (weyl target)) (disksAt 2 ρ)
      (((constantLaw (boundaryCharge 2)).prod (SequenceLaw.source (boundaryCharge 2))).map
        (readPair (criticalJ A))) C (2 + 4/(2:ℝ)^2))
    {q : ℝ} (hq : 0 < q) (hq' : q ≤ 2) {L : ℝ} (hl : 0 < L) :
    let h : (2:ℝ) ∈ Ioc (0:ℝ) 2 := ⟨two_pos,le_rfl⟩
    (selected target (weyl_meas target)
      (disksAt 2 (ExtraField.forgetTwo (ExtraField.withExtraField A q σ))) L).toMeasure =
      (qDisk A (globalFamily A h) q 2 L.toNNReal).toMeasure.map localPair := by
  intro h
  have hu := identify_from_harmonic A h hc (ρ := ρ)
    (by simpa only [lengthFamily,dif_neg (lt_irrefl (2:ℝ))] using he)
  rw [family_local A h q hl]
  apply ExtraField.forget_then_select A σ _ _ hq hq' hl
  rw [hσ,← ExtraField.noise_unit,ExtraField.representative_noise target A two_pos,hu.2,
    ExtraField.noise_unit]

end Palm.MarkLimit.Block
end DiskDet.TripleAction
