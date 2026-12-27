import DiskDet.CriticalLength
import DiskDet.LocalDual
import DiskDet.PerimeterMarking
import DiskDet.UniformEmbeddingTheorem
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! ## CriticalLocalization -/
section
/-!
# Critical localization for the uniform embedding formula

Appendix B, from the ordered marks to the removal of the cutoffs.
The state retains the local negative Sobolev field, the whole finite
perimeter measure and a counterclockwise triple.

* `compact_separated` and `chi_support` control the integration domains.
* `left_disk_integral` and `restore_disk` identify the disintegration
  and the Gaussian restoration for the project's infinite disk law.
* `critical_left` uses convergence in probability of the centered lengths.
* `perimeter_scaling` gives the exact change of the perimeter measure.
* `critical_passage` combines both local limits and determines one positive
  constant for the entire limiting law.

The final implication is a step in Proposition 3.6. It does not construct
the chaos, the disk slices, or the action, and does not prove the input
subcritical identity. The parameter measure in this implication must be
instantiated by positive Lebesgue length times the inverse-mark Haar law.
-/

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace DiskDet.CriticalLocalization
open Sobolev PerimeterDraw UniformEmbedding MobiusChart
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

section Triples

/-- The underlying points of a counterclockwise triple. -/
def marks (p : Triple) : Points :=
  (⟨p.val.1,p.property.1⟩,⟨p.val.2.1,p.property.2.1⟩,⟨p.val.2.2,p.property.2.2.1⟩)

theorem marks_cont : Continuous marks := by
  unfold marks
  fun_prop

theorem marks_distinct (p : Triple) : distinct (marks p) := by
  obtain ⟨_,_,_,ha,hb,hc⟩ := p.property
  refine ⟨fun e => ha (congrArg Subtype.val e),fun e => hb (congrArg Subtype.val e),?_⟩
  intro he
  have h : p.val.2.1 = p.val.2.2 := congrArg Subtype.val he
  rw [h] at hc
  exact lt_irrefl _ hc

theorem marks_cyclic (t p : Triple) : cyclic t (marks p) = p := by
  rw [cyclic_eq t (marks_distinct p)]
  apply Subtype.ext
  rw [sortMarks_val]
  split
  · rfl
  · exact False.elim (by apply_assumption; exact p.property.2.2.2.2.2)

def spacing (w : Points) : ℝ :=
  min (dist w.1 w.2.1) (min (dist w.1 w.2.2) (dist w.2.1 w.2.2))

theorem spacing_cont : Continuous spacing := by unfold spacing; fun_prop

theorem spacing_pos (w : Points) : 0 < spacing w ↔ distinct w := by
  simp only [spacing,lt_min_iff,dist_pos,distinct]

theorem compact_separated (t : Triple) {δ : ℝ} (hδ : 0 < δ) :
    IsCompact {p : Triple | δ ≤ spacing (marks p)} := by
  letI : CompactSpace Boundary := by
    apply isCompact_iff_compactSpace.mp
    simpa only [Metric.sphere,dist_zero_right] using isCompact_sphere (0 : ℂ) 1
  let S := {w : Points | δ ≤ spacing w}
  have hS : IsCompact S := (isClosed_le continuous_const spacing_cont).isCompact
  have hC : ContinuousOn (cyclic t) S := fun w hw =>
    (cyclic_cont t ((spacing_pos w).mp (hδ.trans_le hw))).continuousWithinAt
  apply (hS.image_of_continuousOn hC).of_isClosed_subset
    (isClosed_le continuous_const (spacing_cont.comp marks_cont))
  exact fun p hp => ⟨marks p,hp,marks_cyclic t p⟩

end Triples

section Windows
attribute [local instance] perimeter_countable perimeter_pseudo

/-- Local harmonic observation, full finite length, and ordered marks. -/
abbrev State := (LocalDual × Perimeter) × Triple

def center (z : State) := localRead average z.1.1
def mass (z : State) : ℝ := (finite z.1.2).mass
def upper (z : State) := max |center z| (mass z)
def lower (z : State) := min (mass z) (spacing (marks z.2))

theorem center_cont : Continuous center :=
  (localRead average).continuous.comp (continuous_fst.comp continuous_fst)

theorem mass_cont : Continuous mass :=
  NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp
    (show Continuous (fun z : State => finite z.1.2) from continuous_snd.comp continuous_fst))

theorem lower_nonneg (z : State) : 0 ≤ lower z :=
  le_min (NNReal.coe_nonneg _) ((spacing_pos _).mpr (marks_distinct z.2)).le

def radius (n : ℕ) := (n : ℝ) + 1

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

/-- The cutoff in the proof of the critical uniform embedding formula. -/
def chi (n : ℕ) (z : State) :=
  max 0 (min 1 (min (radius n - upper z) (radius n * lower z - 1)))

theorem chi_cont (n : ℕ) : Continuous (chi n) := by
  have hu : Continuous upper := center_cont.abs.max mass_cont
  have hl : Continuous lower := mass_cont.min (spacing_cont.comp (marks_cont.comp continuous_snd))
  exact continuous_const.max (continuous_const.min ((continuous_const.sub hu).min
    ((continuous_const.mul hl).sub continuous_const)))

theorem chi_bounds (n : ℕ) (z : State) : chi n z ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem chi_mono (z : State) : Monotone (fun n => chi n z) := by
  intro n m h
  have hr : radius n ≤ radius m := by unfold radius; gcongr
  exact max_le_max le_rfl (min_le_min le_rfl (min_le_min (sub_le_sub hr le_rfl)
    (sub_le_sub (mul_le_mul_of_nonneg_right hr (lower_nonneg z)) le_rfl)))

theorem chi_support {n : ℕ} {z : State} (h : chi n z ≠ 0) :
    |center z| ≤ radius n ∧ mass z ∈ Icc (radius n)⁻¹ (radius n) ∧
      (radius n)⁻¹ ≤ spacing (marks z.2) := by
  have hh := lt_of_le_of_ne (chi_bounds n z).1 (Ne.symm h)
  simp only [chi,lt_max_iff,lt_self_iff_false,false_or,lt_min_iff,sub_pos] at hh
  have hl : (radius n)⁻¹ ≤ lower z := by
    rw [← one_div,div_le_iff₀' (radius_pos n)]
    exact hh.2.2.le
  exact ⟨(le_max_left _ _).trans hh.2.1.le,
    ⟨hl.trans (min_le_left _ _),(le_max_right _ _).trans hh.2.1.le⟩,
    hl.trans (min_le_right _ _)⟩

theorem chi_eventually {z : State} (h : 0 < mass z) :
    ∀ᶠ n in atTop, chi n z = 1 := by
  have hl : 0 < lower z := lt_min h ((spacing_pos _).mpr (marks_distinct z.2))
  obtain ⟨k,hk⟩ := exists_nat_ge (max (upper z + 1) (2 / lower z))
  filter_upwards [eventually_ge_atTop k] with n hn
  have hr := hk.trans ((Nat.cast_le.mpr hn).trans
    (show (n : ℝ) ≤ radius n from le_add_of_nonneg_right zero_le_one))
  have h₁ : 1 ≤ radius n - upper z := by linarith [(max_le_iff.mp hr).1]
  have h₂ : 1 ≤ radius n * lower z - 1 := by
    linarith [(div_le_iff₀ hl).mp (max_le_iff.mp hr).2]
  rw [chi,min_eq_left (le_min h₁ h₂),max_eq_right zero_le_one]

theorem compact_marks (t : Triple) (n : ℕ) :
    ∃ K : Set Triple, IsCompact K ∧ ∀ z : State, chi n z ≠ 0 → z.2 ∈ K :=
  ⟨_,compact_separated t (inv_pos.mpr (radius_pos n)), fun _ h => (chi_support h).2.2⟩

end Windows

section Center
attribute [local instance] perimeter_countable perimeter_pseudo

open TwoCharge SequenceLaw Readout

/-- The harmonic part of the infinite Weyl field at a fixed zero mode. -/
def shifted (c : ℝ) (y : TwoCharge.Seq) : H0 :=
  field id harmonicImage y + c • oneImage

theorem shifted_meas : Measurable (Function.uncurry shifted) :=
  ((measurable_field id harmonicImage).comp measurable_snd).add
    (measurable_fst.smul measurable_const)

theorem shifted_center {b : ℝ} (hb : 0 < b) (c : ℝ) :
    ∀ᵐ y ∂source b, localRead average (localCode (shifted c y)) = c := by
  have ha (j : ℕ) : readTest average (harmonicImage j) = 0 := by
    rw [harmonicImage,HarmonicMass.planeMode,read_plane]
    exact HarmonicMoments.harmonic_constant_pairing j
  have hu : readTest average oneImage = 1 := by
    rw [oneImage,read_plane]
    simpa only [one_mul] using HarmonicMoments.constant_pairing
  filter_upwards [annihilate_series harmonicImage harmonic_summable (readTest average) ha hb]
    with y hy
  rw [localRead_code,shifted,map_add,hy,map_smul,hu,smul_eq_mul,mul_one,zero_add]

def record (J : H0 → Perimeter) (h : H0) : DiskPair := (h,J h)

theorem record_measurable {J : H0 → Perimeter} (hJ : Measurable J) :
    Measurable (record J) := measurable_id'.prodMk hJ

def sliceLaw (b c : ℝ) {J : H0 → Perimeter} (hJ : Measurable J) : Ensemble :=
  ProbabilityMeasure.map (⟨source b,inferInstance⟩ : ProbabilityMeasure TwoCharge.Seq)
    ((record_measurable hJ).comp (shifted_meas.comp
      (measurable_const (a := c) |>.prodMk measurable_id'))).aemeasurable

def localize (z : DiskPair × Triple) : State :=
  ((localCode z.1.1,z.1.2),z.2)

theorem localize_cont : Continuous localize :=
  ((localCode.continuous.comp (continuous_fst.comp continuous_fst)).prodMk
    (continuous_snd.comp continuous_fst)).prodMk continuous_snd

def orderedLocal (t : Triple) (ρ : Ensemble) : ProbabilityMeasure State :=
  (orderedDisk t ρ).map localize_cont.measurable.aemeasurable

theorem orderedLocal_test (t : Triple) (ρ : Ensemble)
    {F : State → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂(orderedLocal t ρ).toMeasure) =
      ∫⁻ x, ∫⁻ w, F ((localCode x.1,x.2),cyclic t w) ∂iid x.2 ∂ρ.toMeasure := by
  rw [orderedLocal,ProbabilityMeasure.toMeasure_map,lintegral_map hF localize_cont.measurable]
  exact orderedDisk_test t ρ (hF.comp localize_cont.measurable)

theorem orderedLocal_limit {μ : ℕ → Ensemble} {ρ : Ensemble}
    (h : Tendsto μ atTop (𝓝 ρ)) (t : Triple)
    (hd : ∀ᵐ x ∂ρ.toMeasure, finite x.2 ≠ 0 ∧ NoAtoms (finite x.2).toMeasure) :
    Tendsto (fun i => orderedLocal t (μ i)) atTop (𝓝 (orderedLocal t ρ)) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (orderedDisk_limit h t hd) localize_cont

theorem orderedLocal_fst (t : Triple) (ρ : Ensemble) :
    (orderedLocal t ρ).toMeasure.map Prod.fst =
      ρ.toMeasure.map (fun x => (localCode x.1,x.2)) := by
  have hg : Measurable (fun x : DiskPair => (localCode x.1,x.2)) :=
    (measurable_localCode.comp measurable_fst).prodMk measurable_snd
  rw [orderedLocal,ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_fst localize_cont.measurable,
    orderedDisk,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (measurable_fst.comp localize_cont.measurable)
      (measurable_id.prodMap (cyclic_meas t))]
  change (marked ρ.toMeasure).map ((fun x : DiskPair => (localCode x.1,x.2)) ∘ Prod.fst) = _
  rw [← Measure.map_map hg measurable_fst,forget]

theorem slice_center (t : Triple) {b : ℝ} (hb : 0 < b) (c : ℝ)
    {J : H0 → Perimeter} (hJ : Measurable J) :
    ∀ᵐ z ∂(orderedLocal t (sliceLaw b c hJ)).toMeasure, center z = c := by
  have he := orderedLocal_fst t (sliceLaw b c hJ)
  have ha : ∀ᵐ x ∂(orderedLocal t (sliceLaw b c hJ)).toMeasure.map Prod.fst,
      localRead average x.1 = c := by
    rw [he,sliceLaw,ProbabilityMeasure.toMeasure_map]
    have hs : Measurable (record J ∘ Function.uncurry shifted ∘ fun y => (c,y)) :=
      (record_measurable hJ).comp
      (shifted_meas.comp ((measurable_const (a := c)).prodMk measurable_id'))
    have hg : Measurable (fun x : DiskPair => (localCode x.1,x.2)) :=
      (measurable_localCode.comp measurable_fst).prodMk measurable_snd
    rw [Measure.map_map hg hs]
    apply (ae_map_iff (hg.comp hs).aemeasurable
      (measurableSet_eq_fun ((localRead average).continuous.measurable.comp measurable_fst)
        measurable_const)).mpr
    exact shifted_center hb c
  exact ae_of_ae_map measurable_fst.aemeasurable ha

end Center

section LocalTest
attribute [local instance] perimeter_countable perimeter_pseudo

/-- Multiplication by the compact localization in the zero mode,
total mass and configuration variables. -/
def window (n : ℕ) (f : State →ᵇ ℝ) : State →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => chi n z * f z)
    ((chi_cont n).mul f.continuous) ‖f‖ (by
      intro z
      rw [norm_mul,Real.norm_of_nonneg (chi_bounds n z).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (chi_bounds n z).2).trans
        (f.norm_coe_le_norm z))

theorem window_bound (n : ℕ) (f : State →ᵇ ℝ) (z : State) :
    ‖window n f z‖ ≤ ‖f‖ := by
  change ‖chi n z * f z‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg (chi_bounds n z).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (chi_bounds n z).2).trans
    (f.norm_coe_le_norm z)

def observeSlice (t : Triple) (n : ℕ) (f : State →ᵇ ℝ)
    (b : ℝ) {J : H0 → Perimeter} (hJ : Measurable J) (c : ℝ) : ℝ :=
  ∫ z, window n f z ∂(orderedLocal t (sliceLaw b c hJ)).toMeasure

theorem slice_bound (t : Triple) (n : ℕ) (f : State →ᵇ ℝ)
    (b : ℝ) {J : H0 → Perimeter} (hJ : Measurable J) (c : ℝ) :
    ‖observeSlice t n f b hJ c‖ ≤ ‖f‖ := by
  unfold observeSlice
  simpa only [Measure.real,measure_univ,ENNReal.toReal_one,one_mul,mul_one] using
    norm_integral_le_of_norm_le_const (μ := (orderedLocal t (sliceLaw b c hJ)).toMeasure)
      (ae_of_all _ (window_bound n f))

theorem slice_vanish (t : Triple) (n : ℕ) (f : State →ᵇ ℝ)
    {b : ℝ} (hb : 0 < b) {J : H0 → Perimeter} (hJ : Measurable J)
    {c : ℝ} (hc : radius n < |c|) : observeSlice t n f b hJ c = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [slice_center t hb c hJ] with z hz
  have he : chi n z = 0 := by
    by_contra hn
    exact (not_le.mpr hc) (hz ▸ (chi_support hn).1)
  change chi n z * f z = 0
  rw [he,zero_mul]

theorem slice_limit (t : Triple) (n : ℕ) (f : State →ᵇ ℝ)
    {ρ : Ensemble} {μ : ℕ → Ensemble}
    (h : Tendsto μ atTop (𝓝 ρ))
    (hd : ∀ᵐ x ∂ρ.toMeasure, finite x.2 ≠ 0 ∧ NoAtoms (finite x.2).toMeasure) :
    Tendsto (fun i => ∫ z, window n f z ∂(orderedLocal t (μ i)).toMeasure) atTop
      (𝓝 (∫ z, window n f z ∂(orderedLocal t ρ).toMeasure)) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (orderedLocal_limit h t hd) (window n f)

open TwoCharge SequenceLaw ProbabilityTheory

def sliceKernel (t : Triple) (b : ℝ) {J : H0 → Perimeter} (hJ : Measurable J) :
    Kernel ℝ State :=
  ⟨fun c => (orderedLocal t (sliceLaw b c hJ)).toMeasure,by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    let F := s.indicator (fun _ => (1 : ℝ≥0∞))
    have hF : Measurable F := measurable_const.indicator hs
    let G : DiskPair × Points → ℝ≥0∞ := fun z => F (localize (z.1,cyclic t z.2))
    have hG : Measurable G := hF.comp (localize_cont.measurable.comp
      (measurable_fst.prodMk ((cyclic_meas t).comp measurable_snd)))
    let H (x : DiskPair) := ∫⁻ w, G (x,w) ∂iid x.2
    have hH : Measurable H := joint_test measurable_snd hG
    have he (c : ℝ) : (orderedLocal t (sliceLaw b c hJ)).toMeasure s =
        ∫⁻ y, H (record J (shifted c y)) ∂source b := by
      rw [← lintegral_indicator_one hs]
      change (∫⁻ z, F z ∂(orderedLocal t (sliceLaw b c hJ)).toMeasure) = _
      rw [orderedLocal_test t _ hF]
      change (∫⁻ x, H x ∂(sliceLaw b c hJ).toMeasure) = _
      rw [sliceLaw,ProbabilityMeasure.toMeasure_map,lintegral_map hH
        ((record_measurable hJ).comp (shifted_meas.comp
          ((measurable_const (a := c)).prodMk measurable_id')))]
      rfl
    simp_rw [he]
    exact (hH.comp ((record_measurable hJ).comp shifted_meas)).lintegral_prod_right'⟩

instance sliceMarkov (t : Triple) (b : ℝ) {J : H0 → Perimeter} (hJ : Measurable J) :
    IsMarkovKernel (sliceKernel t b hJ) :=
  ⟨fun c => (orderedLocal t (sliceLaw b c hJ)).property⟩

theorem slice_meas (t : Triple) (n : ℕ) (f : State →ᵇ ℝ)
    (b : ℝ) {J : H0 → Perimeter} (hJ : Measurable J) :
    Measurable (observeSlice t n f b hJ) := by
  exact ((window n f).continuous.stronglyMeasurable.integral_kernel (κ := sliceKernel t b hJ)).measurable

end LocalTest

section Removal
attribute [local instance] perimeter_countable perimeter_pseudo

def localized (μ : Measure State) (n : ℕ) : Measure State :=
  μ.withDensity (fun z => ENNReal.ofReal (chi n z))

theorem localized_mono (μ : Measure State) : Monotone (localized μ) :=
  fun _ _ h => withDensity_mono (ae_of_all _ fun z => ENNReal.ofReal_le_ofReal (chi_mono z h))

theorem localized_recovery (μ : Measure State) (hm : ∀ᵐ z ∂μ, 0 < mass z)
    {s : Set State} (hs : MeasurableSet s) :
    (⨆ n, localized μ n s) = μ s := by
  let g := fun (n : ℕ) (z : State) => ENNReal.ofReal (chi n z)
  have hg : Monotone g := fun _ _ h z => ENNReal.ofReal_le_ofReal (chi_mono z h)
  have he : (fun z => ⨆ n, g n z) =ᵐ[μ.restrict s] (fun _ => (1 : ℝ≥0∞)) := by
    filter_upwards [ae_restrict_of_ae hm] with z hz
    obtain ⟨n,hn⟩ := (chi_eventually hz).exists
    apply le_antisymm
    · apply iSup_le
      intro i
      exact (ENNReal.ofReal_le_ofReal (chi_bounds i z).2).trans_eq ENNReal.ofReal_one
    · exact le_iSup_of_le n (by simp [g,hn])
  have hμ (n : ℕ) : localized μ n s = ∫⁻ z in s, g n z ∂μ := withDensity_apply _ hs
  simp_rw [hμ]
  rw [← lintegral_iSup (fun n => (chi_cont n).measurable.ennreal_ofReal) hg,
    lintegral_congr_ae he]
  simp

theorem localized_positive (μ : Measure State) [NeZero μ] (hm : ∀ᵐ z ∂μ, 0 < mass z) :
    ∃ n, 0 < localized μ n univ := by
  by_contra! h
  have he := localized_recovery μ hm MeasurableSet.univ
  apply NeZero.ne (μ univ)
  rw [← he]
  exact le_antisymm (iSup_le h) bot_le

theorem remove_cutoffs (μ ν : Measure State) (hm : ∀ᵐ z ∂μ, 0 < mass z)
    (hn : ∀ᵐ z ∂ν, 0 < mass z) (a : ℝ≥0∞)
    (he : ∀ n, localized μ n = a • localized ν n) : μ = a • ν := by
  ext s hs
  rw [Measure.smul_apply,smul_eq_mul,← localized_recovery μ hm hs,
    ← localized_recovery ν hn hs,ENNReal.mul_iSup]
  simp_rw [he,Measure.smul_apply,smul_eq_mul]

theorem remove_by_tests (μ ν : Measure State) (hm : ∀ᵐ z ∂μ, 0 < mass z)
    (hn : ∀ᵐ z ∂ν, 0 < mass z)
    (hf : ∀ n, IsFiniteMeasure (localized μ n))
    (hg : ∀ n, IsFiniteMeasure (localized ν n))
    {a : ℝ} (ha : 0 < a)
    (he : ∀ (n : ℕ) (f : State →ᵇ ℝ),
      (∫ z, f z ∂localized μ n) = a * ∫ z, f z ∂localized ν n) :
    μ = ENNReal.ofReal a • ν := by
  apply remove_cutoffs μ ν hm hn
  intro n
  letI := hf n
  letI := hg n
  letI : IsFiniteMeasure (ENNReal.ofReal a • localized ν n) :=
    ⟨by rw [Measure.smul_apply,smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_smul_measure,ENNReal.toReal_ofReal ha.le,smul_eq_mul]
  exact he n f

end Removal

section Ratio
attribute [local instance] perimeter_countable perimeter_pseudo

theorem common_positive (μ ν : Measure State) [NeZero μ] [NeZero ν]
    (hm : ∀ᵐ z ∂μ, 0 < mass z) (hn : ∀ᵐ z ∂ν, 0 < mass z) :
    ∃ n, 0 < localized μ n univ ∧ 0 < localized ν n univ := by
  obtain ⟨i,hi⟩ := localized_positive μ hm
  obtain ⟨j,hj⟩ := localized_positive ν hn
  exact ⟨max i j,hi.trans_le (localized_mono μ (le_max_left _ _) _),
    hj.trans_le (localized_mono ν (le_max_right _ _) _)⟩

theorem one_pos_of_mass {μ : Measure State} [IsFiniteMeasure μ] (h : 0 < μ univ) :
    0 < ∫ z, (1 : State →ᵇ ℝ) z ∂μ := by
  change 0 < ∫ _ : State, (1 : ℝ) ∂μ
  rw [integral_const,smul_eq_mul,mul_one]
  exact ENNReal.toReal_pos h.ne' (measure_ne_top _ _)

/-- The same positive normalization works for all cutoff levels. No prior
control of the normalizing constants and no finiteness of the uncut laws
are required. -/
theorem single_normalization (μ ν : Measure State) [NeZero μ] [NeZero ν]
    (hm : ∀ᵐ z ∂μ, 0 < mass z) (hn : ∀ᵐ z ∂ν, 0 < mass z)
    (hf : ∀ n, IsFiniteMeasure (localized μ n))
    (hg : ∀ n, IsFiniteMeasure (localized ν n))
    (A : ℕ → ℝ) (L R : ℕ → ℕ → (State →ᵇ ℝ) → ℝ)
    (he : ∀ i n f, L i n f = A i * R i n f)
    (hl : ∀ n f, Tendsto (fun i => L i n f) atTop (𝓝 (∫ z, f z ∂localized μ n)))
    (hr : ∀ n f, Tendsto (fun i => R i n f) atTop (𝓝 (∫ z, f z ∂localized ν n))) :
    ∃ a : ℝ, 0 < a ∧ Tendsto A atTop (𝓝 a) ∧ μ = ENNReal.ofReal a • ν := by
  obtain ⟨k,hk,hk'⟩ := common_positive μ ν hm hn
  letI := hf k
  letI := hg k
  have hp := one_pos_of_mass hk
  have hq := one_pos_of_mass hk'
  have ht := (hl k 1).div (hr k 1) hq.ne'
  have ha : Tendsto A atTop
      (𝓝 ((∫ z, (1 : State →ᵇ ℝ) z ∂localized μ k) /
        (∫ z, (1 : State →ᵇ ℝ) z ∂localized ν k))) := by
    apply ht.congr'
    filter_upwards [(hr k 1).eventually (lt_mem_nhds hq)] with i hi
    exact (div_eq_iff (ne_of_gt hi)).mpr (he i k 1)
  refine ⟨_,div_pos hp hq,ha,remove_by_tests μ ν hm hn hf hg (div_pos hp hq) ?_⟩
  intro n f
  exact tendsto_nhds_unique (hl n f)
    ((ha.mul (hr n f)).congr' (Eventually.of_forall fun i => (he i n f).symm))

end Ratio

section Shift
attribute [local instance] perimeter_countable perimeter_pseudo

/-- The left-hand integral after cutting off the recovered harmonic part.
Its weight is the density of TwoCharge.constantLaw. -/
def leftTest (t : Triple) (n : ℕ) (f : State →ᵇ ℝ)
    (b : ℝ) {J : H0 → Perimeter} (hJ : Measurable J) :=
  ∫ c : ℝ, Real.exp (-(b^2)*c) * observeSlice t n f b hJ c

theorem left_restrict (t : Triple) (n : ℕ) (f : State →ᵇ ℝ)
    {b : ℝ} (hb : 0 < b) {J : H0 → Perimeter} (hJ : Measurable J) :
    leftTest t n f b hJ = ∫ c : ℝ in Icc (-radius n) (radius n),
      Real.exp (-(b^2)*c) * observeSlice t n f b hJ c := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro c hc
  have h : radius n < |c| := lt_of_not_ge (fun he => hc (abs_le.mp he))
  rw [slice_vanish t n f hb hJ h,mul_zero]

/-- For the left side, convergence at each fixed zero mode suffices.
The approximating perimeters may have atoms. -/
theorem left_limit (t : Triple) (n : ℕ) (f : State →ᵇ ℝ)
    {b : ℕ → ℝ} {d : ℝ} (hb : ∀ i, 0 < b i) (hd : 0 < d)
    (hbd : Tendsto b atTop (𝓝 d))
    {J : ℕ → H0 → Perimeter} {K : H0 → Perimeter}
    (hJ : ∀ i, Measurable (J i)) (hK : Measurable K)
    (h : ∀ c, Tendsto (fun i => sliceLaw (b i) c (hJ i)) atTop (𝓝 (sliceLaw d c hK)))
    (ha : ∀ c, ∀ᵐ x ∂(sliceLaw d c hK).toMeasure,
      finite x.2 ≠ 0 ∧ NoAtoms (finite x.2).toMeasure) :
    Tendsto (fun i => leftTest t n f (b i) (hJ i)) atTop (𝓝 (leftTest t n f d hK)) := by
  have he (i : ℕ) := left_restrict t n f (hb i) (hJ i)
  simp_rw [he,left_restrict t n f hd hK]
  obtain ⟨M,hM⟩ := (hbd.pow 2).bddAbove_range
  refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp (M * radius n) * ‖f‖)
    (fun i => (Measurable.mul (by fun_prop) (slice_meas t n f (b i) (hJ i))).aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · intro i
    filter_upwards [ae_restrict_mem (measurableSet_Icc (a := -radius n) (b := radius n))]
      with c hc
    have hm : b i ^ 2 ≤ M := hM (mem_range_self i)
    have hle : -(b i ^ 2) * c ≤ M * radius n := by
      rw [neg_mul,← mul_neg]
      exact (mul_le_mul_of_nonneg_left (neg_le.mp hc.1) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hm (radius_pos n).le)
    rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (Real.exp_le_exp.mpr hle) (slice_bound t n f _ (hJ i) c)
      (norm_nonneg _) (Real.exp_pos _).le
  · refine ae_of_all _ fun c => ?_
    exact (((hbd.pow 2).neg.mul_const c).rexp).mul (slice_limit t n f (h c) (ha c))

end Shift

section Left
attribute [local instance] perimeter_countable perimeter_pseudo

open TwoCharge SequenceLaw ProbabilityTheory

def leftLaw (t : Triple) (b : ℝ) {J : H0 → Perimeter} (hJ : Measurable J) : Measure State :=
  sliceKernel t b hJ ∘ₘ constantLaw b

theorem left_integral (t : Triple) (b : ℝ) {J : H0 → Perimeter} (hJ : Measurable J)
    {F : State → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂leftLaw t b hJ) =
      ∫⁻ c, ∫⁻ z, F z ∂(orderedLocal t (sliceLaw b c hJ)).toMeasure ∂constantLaw b :=
  Measure.lintegral_bind (sliceKernel t b hJ).aemeasurable hF.aemeasurable

theorem center_law (t : Triple) {b : ℝ} (hb : 0 < b)
    {J : H0 → Perimeter} (hJ : Measurable J) :
    (leftLaw t b hJ).map center = constantLaw b := by
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF center_cont.measurable,left_integral t b hJ (F := fun z => F (center z)) (hF.comp center_cont.measurable)]
  apply lintegral_congr
  intro c
  calc
    _ = ∫⁻ _ : State, F c ∂(orderedLocal t (sliceLaw b c hJ)).toMeasure := by
      apply lintegral_congr_ae
      filter_upwards [slice_center t hb c hJ] with z hz
      exact congrArg F hz
    _ = _ := by simp

theorem constant_finite (b r : ℝ) : constantLaw b (Icc (-r) r) < ⊤ := by
  rw [constantLaw,withDensity_apply _ measurableSet_Icc]
  have hi : IntegrableOn (fun c : ℝ => Real.exp (-(b^2)*c)) (Icc (-r) r) :=
    (show Continuous (fun c : ℝ => Real.exp (-(b^2)*c)) by fun_prop).integrableOn_Icc
  exact (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun _ => (Real.exp_pos _).le)).mp hi.hasFiniteIntegral

theorem left_finite (t : Triple) {b : ℝ} (hb : 0 < b)
    {J : H0 → Perimeter} (hJ : Measurable J) (n : ℕ) :
    IsFiniteMeasure (localized (leftLaw t b hJ) n) := by
  constructor
  rw [localized,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have h := constant_finite b (radius n)
  rw [← center_law t hb hJ,Measure.map_apply center_cont.measurable measurableSet_Icc,
    ← lintegral_indicator_one (center_cont.measurable measurableSet_Icc)] at h
  refine lt_of_le_of_lt (lintegral_mono fun z => ?_) h
  by_cases he : chi n z = 0
  · simp [he]
  rw [indicator_of_mem (show z ∈ center ⁻¹' Icc (-radius n) (radius n)
    from abs_le.mp (chi_support he).1)]
  exact (ENNReal.ofReal_le_ofReal (chi_bounds n z).2).trans_eq ENNReal.ofReal_one

theorem window_integrable (μ : Measure State) (n : ℕ) [IsFiniteMeasure (localized μ n)]
    (f : State →ᵇ ℝ) : Integrable (window n f) μ := by
  have h := (integrable_withDensity_iff_integrable_smul'
    (μ := μ) (chi_cont n).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp (f.integrable (localized μ n))
  simp_rw [fun z => ENNReal.toReal_ofReal (chi_bounds n z).1,smul_eq_mul] at h
  exact h

theorem window_integral (μ : Measure State) (n : ℕ) (f : State →ᵇ ℝ) :
    (∫ z, f z ∂localized μ n) = ∫ z, window n f z ∂μ := by
  rw [localized,integral_withDensity_eq_integral_toReal_smul
    (chi_cont n).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [fun z => ENNReal.toReal_ofReal (chi_bounds n z).1,smul_eq_mul]
  rfl

theorem left_iterated (t : Triple) {b : ℝ} (hb : 0 < b)
    {J : H0 → Perimeter} (hJ : Measurable J) (n : ℕ) (f : State →ᵇ ℝ) :
    (∫ z, f z ∂localized (leftLaw t b hJ) n) =
      ∫ c, observeSlice t n f b hJ c ∂constantLaw b := by
  letI := left_finite t hb hJ n
  have hi := window_integrable (leftLaw t b hJ) n f
  rw [window_integral]
  rw [leftLaw,Measure.comp_eq_comp_const_apply] at hi ⊢
  rw [Kernel.integral_comp hi]
  rfl

end Left

section DiskIdentity
attribute [local instance] perimeter_countable perimeter_pseudo

open TwoCharge SequenceLaw Readout

theorem extract_law (B : SmoothBasis) {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    (diskLaw B p b).map (extractHarmonic B.e) = (reference 1 b).map residual := by
  rw [← (coupled_law B hp b).map_eq,
    Measure.map_map (measurable_extractHarmonic B.e) (coupled_law B hp b).measurable]
  exact Measure.map_congr (coupled_extract B hp hb)

theorem residual_meas : Measurable residual :=
  ((measurable_field id harmonicImage).comp (measurable_snd.comp measurable_fst)).add
    (measurable_snd.smul measurable_const)

private theorem forget_first {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y)
    [SFinite ν] (τ : Measure Z) [SFinite τ] {g : Z × Y → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z, g (z.2,z.1.2) ∂(μ.prod ν).prod τ) =
      ∫⁻ c, ∫⁻ y, g (c,y) ∂ν ∂τ := by
  have hr : Measurable (fun z : (X × Y) × Z => g (z.2,z.1.2)) :=
    hg.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  rw [lintegral_prod_symm' _ hr]
  apply lintegral_congr
  intro c
  have hh : Measurable (fun z : X × Y => g (c,z.2)) :=
    hg.comp (measurable_const.prodMk measurable_snd)
  rw [lintegral_prod _ hh.aemeasurable]
  simp

theorem residual_integral (b : ℝ) {T : H0 → ℝ≥0∞} (hT : Measurable T) :
    (∫⁻ z, T (residual z) ∂reference 1 b) =
      ∫⁻ c, ∫⁻ y, T (shifted c y) ∂source b ∂constantLaw b := by
  exact forget_first (source 1) (source b) (constantLaw b)
    (g := fun z => T (shifted z.1 z.2)) (hT.comp shifted_meas)

theorem harmonic_integral (B : SmoothBasis) {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    {T : H0 → ℝ≥0∞} (hT : Measurable T) :
    (∫⁻ w, T (extractHarmonic B.e w) ∂diskLaw B p b) =
      ∫⁻ c, ∫⁻ y, T (shifted c y) ∂source b ∂constantLaw b := by
  rw [← lintegral_map hT (measurable_extractHarmonic B.e),extract_law B hp hb,
    lintegral_map hT residual_meas]
  exact residual_integral b hT

/-- The marked law defined by integration in the zero mode agrees on every
nonnegative Borel test with direct marking after harmonic recovery from the
infinite disk law. This is independent of the positive bulk charge. -/
theorem left_disk_integral (B : SmoothBasis) {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    (t : Triple) {J : H0 → Perimeter} (hJ : Measurable J)
    {F : State → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂leftLaw t b hJ) =
      ∫⁻ w, ∫⁻ m, F ((localCode (extractHarmonic B.e w),J (extractHarmonic B.e w)),cyclic t m)
        ∂iid (J (extractHarmonic B.e w)) ∂diskLaw B p b := by
  let G : DiskPair × Points → ℝ≥0∞ := fun z => F (localize (z.1,cyclic t z.2))
  have hG : Measurable G := hF.comp (localize_cont.measurable.comp
    (measurable_fst.prodMk ((cyclic_meas t).comp measurable_snd)))
  let H (x : DiskPair) := ∫⁻ w, G (x,w) ∂iid x.2
  have hH : Measurable H := joint_test measurable_snd hG
  have he := harmonic_integral B hp hb (hH.comp (record_measurable hJ))
  refine Eq.trans ?_ he.symm
  rw [left_integral t b hJ hF]
  apply lintegral_congr
  intro c
  rw [orderedLocal_test t _ hF]
  change (∫⁻ x, H x ∂(sliceLaw b c hJ).toMeasure) = _
  rw [sliceLaw,ProbabilityMeasure.toMeasure_map,lintegral_map hH
    ((record_measurable hJ).comp (shifted_meas.comp
      ((measurable_const (a := c)).prodMk measurable_id')))]
  rfl

theorem left_localized (t : Triple) {b : ℝ} (hb : 0 < b)
    {J : H0 → Perimeter} (hJ : Measurable J) (n : ℕ) (f : State →ᵇ ℝ) :
    (∫ z, f z ∂localized (leftLaw t b hJ) n) = leftTest t n f b hJ := by
  rw [left_iterated t hb hJ,constantLaw,integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul,leftTest]

def finiteLeft (t : Triple) {b : ℝ} (hb : 0 < b)
    {J : H0 → Perimeter} (hJ : Measurable J) (n : ℕ) : FiniteMeasure State :=
  ⟨localized (leftLaw t b hJ) n,left_finite t hb hJ n⟩

theorem finiteLeft_limit (t : Triple) (n : ℕ)
    {b : ℕ → ℝ} {d : ℝ} (hb : ∀ i, 0 < b i) (hd : 0 < d)
    (hbd : Tendsto b atTop (𝓝 d))
    {J : ℕ → H0 → Perimeter} {K : H0 → Perimeter}
    (hJ : ∀ i, Measurable (J i)) (hK : Measurable K)
    (h : ∀ c, Tendsto (fun i => sliceLaw (b i) c (hJ i)) atTop (𝓝 (sliceLaw d c hK)))
    (ha : ∀ c, ∀ᵐ x ∂(sliceLaw d c hK).toMeasure,
      finite x.2 ≠ 0 ∧ NoAtoms (finite x.2).toMeasure) :
    Tendsto (fun i => finiteLeft t (hb i) (hJ i) n) atTop (𝓝 (finiteLeft t hd hK n)) := by
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  change Tendsto (fun i => ∫ z, f z ∂localized (leftLaw t (b i) (hJ i)) n)
    atTop (𝓝 (∫ z, f z ∂localized (leftLaw t d hK) n))
  simp_rw [fun i => left_localized t (hb i) (hJ i) n f,left_localized t hd hK n f]
  exact left_limit t n f hb hd hbd hJ hK h ha

end DiskIdentity

section Disintegration
attribute [local instance] perimeter_countable perimeter_pseudo

open SequenceLaw TwoCharge Readout

/-- Realize all boundary precisions from one standard harmonic Gaussian series. -/
def common (b c : ℝ) (y : TwoCharge.Seq) :=
  (1/b) • field id harmonicImage y + c • oneImage

theorem common_meas (b c : ℝ) : Measurable (common b c) :=
  (measurable_const.smul (measurable_field id harmonicImage)).add measurable_const

theorem common_limit {b : ℕ → ℝ} {d : ℝ} (hd : 0 < d) (h : Tendsto b atTop (𝓝 d))
    (c : ℝ) (y : TwoCharge.Seq) :
    Tendsto (fun i => common (b i) c y) atTop (𝓝 (common d c y)) :=
  ((tendsto_const_nhds.div h hd.ne').smul_const _).add tendsto_const_nhds

theorem common_ae (b c : ℝ) :
    (shifted c ∘ Readout.scale (1/b)) =ᵐ[source 1] common b c := by
  rw [standard_source]
  filter_upwards [Quenched.gaussian_partial_ae _ harmonic_summable] with y hy
  have hh : field id harmonicImage y = _ := hy.limUnder_eq
  change field id harmonicImage (Readout.scale (1/b) y) + c • oneImage =
    (1/b) • field id harmonicImage y + c • oneImage
  rw [field_scale id harmonicImage y hy,hh]

theorem shifted_law {b : ℝ} (hb : 0 < b) (c : ℝ) :
    (source b).map (shifted c) = (source 1).map (common b c) := by
  have hs : Measurable (Readout.scale (1/b)) := by unfold Readout.scale; fun_prop
  have hm : Measurable (shifted c) :=
    (measurable_field id harmonicImage).add measurable_const
  have he : source b = (source 1).map (Readout.scale (1/b)) :=
    (full_transport_law one_pos hb).symm
  rw [he,Measure.map_map hm hs]
  exact Measure.map_congr (common_ae b c)

theorem slice_common {b : ℝ} (hb : 0 < b) (c : ℝ) {J : H0 → Perimeter}
    (hJ : Measurable J) :
    (sliceLaw b c hJ).toMeasure = (source 1).map (record J ∘ common b c) := by
  have hm : Measurable (shifted c) :=
    (measurable_field id harmonicImage).add measurable_const
  rw [sliceLaw,ProbabilityMeasure.toMeasure_map]
  have he := congrArg (Measure.map (record J)) (shifted_law hb c)
  rw [Measure.map_map (record_measurable hJ) hm,
    Measure.map_map (record_measurable hJ) (common_meas b c)] at he
  exact he

theorem slice_from_length {b : ℕ → ℝ} {d : ℝ} (hb : ∀ i, 0 < b i) (hd : 0 < d)
    (hbd : Tendsto b atTop (𝓝 d)) (c : ℝ)
    {J : ℕ → H0 → Perimeter} {K : H0 → Perimeter}
    (hJ : ∀ i, Measurable (J i)) (hK : Measurable K)
    (h : CriticalLength.InProbability (source 1)
      (fun i y => J i (common (b i) c y)) (fun y => K (common d c y))) :
    Tendsto (fun i => sliceLaw (b i) c (hJ i)) atTop (𝓝 (sliceLaw d c hK)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have he (q : ℝ) (hq : 0 < q) {U : H0 → Perimeter} (hU : Measurable U) :
      (∫ x, f x ∂(sliceLaw q c hU).toMeasure) =
        ∫ y, f (record U (common q c y)) ∂source 1 := by
    rw [slice_common hq c hU,integral_map
      ((record_measurable hU).comp (common_meas q c)).aemeasurable
      f.continuous.aestronglyMeasurable]
    rfl
  simp_rw [fun i => he _ (hb i) (hJ i),he _ hd hK]
  apply tendsto_of_subseq_tendsto
  intro u hu
  obtain ⟨r,_,hr⟩ := strictMono_subseq_of_tendsto_atTop hu
  obtain ⟨v,hv,ha⟩ := h (u ∘ r) hr
  refine ⟨r ∘ v,?_⟩
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · intro i
    exact (f.continuous.measurable.comp
      ((record_measurable (hJ _)).comp (common_meas _ _))).aestronglyMeasurable
  · exact integrable_const _
  · exact fun i => ae_of_all _ fun y => f.norm_coe_le_norm _
  · filter_upwards [ha] with y hy
    have ht := (common_limit hd hbd c y).comp (hr.comp hv).tendsto_atTop
    exact (f.continuous.tendsto _).comp (ht.prodMk_nhds hy)

end Disintegration

section Scaling
attribute [local instance] perimeter_countable perimeter_pseudo

open TwoCharge SequenceLaw

theorem dilate_limit {a : ℕ → ℝ≥0} {r : ℝ≥0} (ha : Tendsto a atTop (𝓝 r))
    {v : ℕ → Perimeter} {w : Perimeter} (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun i => dilate (a i) (v i)) atTop (𝓝 (dilate r w)) := by
  have ht : Tendsto (fun i => finite (v i)) atTop (𝓝 (finite w)) := hv
  change Tendsto (fun i => a i • finite (v i)) atTop (𝓝 (r • finite w))
  apply FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mpr
  intro f
  simp only [FiniteMeasure.smul_testAgainstNN_apply,smul_eq_mul]
  exact ha.mul (FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mp ht f)

def multiplier (s c : ℝ) : ℝ≥0 := ⟨Real.exp (s*c),(Real.exp_pos _).le⟩

theorem multiplier_pos (s c : ℝ) : 0 < multiplier s c := Real.exp_pos _

theorem multiplier_cont (c : ℝ) : Continuous (fun s => multiplier s c) := by
  unfold multiplier
  fun_prop

/-- A shift law is needed only on the common Gaussian realization and
separately for each constant. There is no intersection over all shifts. -/
def ShiftLaw (b s : ℝ) (J : H0 → Perimeter) : Prop :=
  ∀ c, ∀ᵐ y ∂source 1,
    J (common b c y) = dilate (multiplier s c) (J (common b 0 y))

theorem shifted_in_probability {b s : ℕ → ℝ} {d r : ℝ} (hs : Tendsto s atTop (𝓝 r))
    {J : ℕ → H0 → Perimeter} {K : H0 → Perimeter}
    (hj : ∀ i, ShiftLaw (b i) (s i) (J i)) (hk : ShiftLaw d r K)
    (h : CriticalLength.InProbability (source 1)
      (fun i y => J i (common (b i) 0 y)) (fun y => K (common d 0 y))) (c : ℝ) :
    CriticalLength.InProbability (source 1)
      (fun i y => J i (common (b i) c y)) (fun y => K (common d c y)) := by
  intro u hu
  obtain ⟨v,hv,ha⟩ := h u hu
  refine ⟨v,hv,?_⟩
  filter_upwards [ha,hk c,ae_all_iff.mpr (fun i => hj i c)] with y hy he hf
  simp_rw [he,hf]
  exact dilate_limit (((multiplier_cont c).tendsto _).comp
    (hs.comp (hu.comp hv).tendsto_atTop)) hy

theorem slice_good {d r : ℝ} (hd : 0 < d) {K : H0 → Perimeter}
    (hK : Measurable K) (hk : ShiftLaw d r K)
    (ha : ∀ᵐ y ∂source 1, finite (K (common d 0 y)) ≠ 0 ∧
      NoAtoms (finite (K (common d 0 y))).toMeasure) (c : ℝ) :
    ∀ᵐ x ∂(sliceLaw d c hK).toMeasure,
      finite x.2 ≠ 0 ∧ NoAtoms (finite x.2).toMeasure := by
  rw [slice_common hd c hK]
  apply (ae_map_iff ((record_measurable hK).comp (common_meas d c)).aemeasurable good_meas).mpr
  filter_upwards [ha,hk c] with y hy he
  change finite (K (common d c y)) ≠ 0 ∧ NoAtoms (finite (K (common d c y))).toMeasure
  rw [he]
  refine ⟨finite_dilate (multiplier_pos _ _) hy.1,?_⟩
  letI := hy.2
  change NoAtoms (multiplier r c • (finite (K (common d 0 y))).toMeasure)
  exact ⟨fun x => by simp⟩

end Scaling

section Parameter
attribute [local instance] perimeter_countable perimeter_pseudo

open ModeChange SequenceLaw

theorem scaled_shift {b s : ℝ} {J : H0 → Perimeter} (hj : ShiftLaw b s J) (k : ℝ≥0) :
    ShiftLaw b s (dilate k ∘ J) := by
  intro c
  filter_upwards [hj c] with y hy
  simp only [Function.comp_apply,hy]
  change k • (multiplier s c • finite (J (common b 0 y))) =
    multiplier s c • (k • finite (J (common b 0 y)))
  rw [smul_smul,smul_smul,mul_comm]

theorem charge_positive {β : ℝ} (h : 0 < β) : 0 < boundaryCharge β :=
  lt_of_lt_of_le (by norm_num) (charge_lower h)

theorem charge_limit {β : ℕ → ℝ} (h : Tendsto β atTop (𝓝 2)) :
    Tendsto (fun i => boundaryCharge (β i)) atTop (𝓝 2) := by
  have h0 : boundaryCharge 2 = 2 := by norm_num [boundaryCharge]
  exact h0 ▸ (show Tendsto (fun i => boundaryCharge (β i)) atTop (𝓝 (boundaryCharge 2))
    from (tendsto_const_nhds.div h (by norm_num)).add (h.div_const 2))

theorem speed_limit {β : ℕ → ℝ} (h : Tendsto β atTop (𝓝 2)) :
    Tendsto (fun i => speed (boundaryCharge (β i)) (β i)) atTop (𝓝 2) := by
  have h₁ := (h.mul (charge_limit h)).div_const 2
  norm_num at h₁
  exact h₁

/-- Appendix B, left side with the near-critical renormalization. The
remaining length input is only the convergence at zero additive constant,
as in Lemma A.1. No joint convergence of fields, lengths or marks is assumed. -/
theorem critical_left (t : Triple) (n : ℕ)
    {β : ℕ → ℝ} (hb : ∀ i, 0 < β i) (hβ : Tendsto β atTop (𝓝 2))
    (k : ℕ → ℝ≥0) {J : ℕ → H0 → Perimeter} {K : H0 → Perimeter}
    (hJ : ∀ i, Measurable (J i)) (hK : Measurable K)
    (hj : ∀ i, ShiftLaw (boundaryCharge (β i)) (speed (boundaryCharge (β i)) (β i)) (J i))
    (hk : ShiftLaw 2 2 K)
    (h : CriticalLength.InProbability (source 1)
      (fun i y => dilate (k i) (J i (common (boundaryCharge (β i)) 0 y)))
      (fun y => K (common 2 0 y)))
    (ha : ∀ᵐ y ∂source 1, finite (K (common 2 0 y)) ≠ 0 ∧
      NoAtoms (finite (K (common 2 0 y))).toMeasure) :
    Tendsto (fun i => finiteLeft t (charge_positive (hb i))
        ((continuous_dilate (k i)).measurable.comp (hJ i)) n)
      atTop (𝓝 (finiteLeft t (by norm_num : (0:ℝ) < 2) hK n)) := by
  have hp : (0:ℝ) < 2 := by norm_num
  have hq := charge_limit hβ
  have hu (i : ℕ) := (continuous_dilate (k i)).measurable.comp (hJ i)
  apply finiteLeft_limit t n (fun i => charge_positive (hb i)) hp hq hu hK
  · intro c
    apply slice_from_length (fun i => charge_positive (hb i)) hp hq c hu hK
    exact shifted_in_probability (speed_limit hβ) (fun i => scaled_shift (hj i) (k i)) hk h c
  · exact slice_good hp hK hk ha

end Parameter

section LawSupport
attribute [local instance] perimeter_countable perimeter_pseudo

open SequenceLaw TwoCharge ProbabilityTheory

theorem left_nonzero (t : Triple) {b : ℝ} (hb : 0 < b) {J : H0 → Perimeter}
    (hJ : Measurable J) : NeZero (leftLaw t b hJ) := by
  constructor
  intro h
  have he := center_law t hb hJ
  rw [h,Measure.map_zero] at he
  have ha : (volume : Measure ℝ) ≪ constantLaw b :=
    withDensity_absolutelyContinuous' (by fun_prop)
      (ae_of_all _ fun _ => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
  have hv := ha (show constantLaw b univ = 0 by rw [← he]; rfl)
  exact (NeZero.ne ((volume : Measure ℝ) univ)) hv

theorem orderedLocal_positive (t : Triple) (ρ : Ensemble)
    (hm : ∀ᵐ x ∂ρ.toMeasure, finite x.2 ≠ 0) :
    ∀ᵐ z ∂(orderedLocal t ρ).toMeasure, 0 < mass z := by
  have ha : ∀ᵐ x ∂(orderedLocal t ρ).toMeasure.map Prod.fst,
      0 < ((finite x.2).mass : ℝ) := by
    rw [orderedLocal_fst]
    have hg : Measurable (fun x : DiskPair => (localCode x.1,x.2)) :=
      (measurable_localCode.comp measurable_fst).prodMk measurable_snd
    have hc : Continuous (fun x : LocalDual × Perimeter => ((finite x.2).mass : ℝ)) :=
      NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp
        (show Continuous (fun x : LocalDual × Perimeter => finite x.2) from continuous_snd))
    apply (ae_map_iff hg.aemeasurable (measurableSet_lt measurable_const hc.measurable)).mpr
    filter_upwards [hm] with x hx
    exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ((finite x.2).mass_nonzero_iff.mpr hx))
  exact ae_of_ae_map measurable_fst.aemeasurable ha

theorem left_positive (t : Triple) {d r : ℝ} (hd : 0 < d)
    {K : H0 → Perimeter} (hK : Measurable K) (hk : ShiftLaw d r K)
    (ha : ∀ᵐ y ∂source 1, finite (K (common d 0 y)) ≠ 0 ∧
      NoAtoms (finite (K (common d 0 y))).toMeasure) :
    ∀ᵐ z ∂leftLaw t d hK, 0 < mass z := by
  apply Measure.ae_comp_of_ae_ae (measurableSet_lt measurable_const mass_cont.measurable)
  exact ae_of_all _ fun c => orderedLocal_positive t _ ((slice_good hd hK hk ha c).mono
    fun _ hx => hx.1)

theorem forget_restore {μ ν : Measure State} (a : ℝ≥0∞) (he : μ = a • ν)
    (B : SmoothBasis) (p : ℝ) :
    let restore := fun z : (LocalDual × Perimeter) × H0 =>
      (z.1.1 + (1/p) • localCode z.2,z.1.2)
    ((μ.map Prod.fst).prod (gaussianLaw B.e).toMeasure).map restore =
      a • ((ν.map Prod.fst).prod (gaussianLaw B.e).toMeasure).map restore := by
  intro restore
  rw [he,Measure.map_smul,Measure.prod_smul_left,Measure.map_smul]

end LawSupport

section Power
attribute [local instance] perimeter_countable perimeter_pseudo

/-- The power of the near-critical length normalizer, including the
Lebesgue Jacobian. This uses the perimeter law of the uniform criterion. -/
theorem perimeter_scaling (C r : ℝ) {K : ℝ} (hK : 0 < K) :
    (perimeterLaw C (1+r)).map (fun x => K*x) =
      perimeterLaw (C * K ^ r) (1+r) := by
  have he : (fun x => K*x) '' Ioi 0 = Ioi 0 := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact mul_pos hK hx
    · exact fun hy => ⟨y/K,div_pos hy hK,mul_div_cancel₀ _ hK.ne'⟩
  have hd (x : ℝ) (_ : x ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt (fun t => K*t) K (Ioi 0) x := by
    simpa using ((hasDerivAt_id' x).const_mul K).hasDerivWithinAt (s := Ioi 0)
  have hi : InjOn (fun x => K*x) (Ioi 0) :=
    (show StrictMono (fun x => K*x) from fun _ _ h => mul_lt_mul_of_pos_left h hK).injective.injOn
  have hdens (x : ℝ) (hx : 0 < x) :
      K * (C * K ^ r * (K*x) ^ (-(1+r))) = C * x ^ (-(1+r)) := by
    rw [Real.mul_rpow hK.le hx.le]
    have ha : K * K ^ r * K ^ (-(1+r)) = 1 := by
      rw [mul_assoc,← Real.rpow_add hK,show r + -(1+r) = -1 by ring,
        Real.rpow_neg_one,mul_inv_cancel₀ hK.ne']
    linear_combination C * x ^ (-(1+r)) * ha
  apply Measure.ext_of_lintegral
  intro F hF
  have hm : Measurable (fun x => K*x) := measurable_const.mul measurable_id'
  have hj := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hi
    (fun x => ENNReal.ofReal (C * K ^ r * x ^ (-(1+r))) * F x)
  rw [he] at hj
  rw [lintegral_map hF hm,perimeterLaw,perimeterLaw,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (show Measurable
      (fun x => F (K*x)) from hF.comp hm),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF]
  refine Eq.trans ?_ hj.symm
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simp only [Pi.mul_apply,abs_of_pos hK,← mul_assoc,← ENNReal.ofReal_mul hK.le,hdens x hx]

theorem critical_perimeter_law (C : ℝ) {K : ℝ} (hK : 0 < K) {β : ℝ} (hb : 0 < β) :
    (perimeterLaw C (2 + 4/β^2)).map (fun x => K*x) =
      perimeterLaw (C * K ^ (2 * ModeChange.boundaryCharge β / β)) (2 + 4/β^2) := by
  rw [← perimeter_exponent hb (show ModeChange.boundaryCharge β = 2/β + β/2 from rfl)]
  exact perimeter_scaling _ _ hK

end Power

section Restoration
attribute [local instance] perimeter_countable perimeter_pseudo

open TwoCharge SequenceLaw Readout

abbrev Pair := LocalDual × Perimeter
abbrev HarmonicSample := ℝ × TwoCharge.Seq

def readPair (J : H0 → Perimeter) (x : HarmonicSample) : Pair :=
  (localCode (shifted x.1 x.2),J (shifted x.1 x.2))

theorem readPair_meas {J : H0 → Perimeter} (hJ : Measurable J) : Measurable (readPair J) :=
  (measurable_localCode.comp shifted_meas).prodMk (hJ.comp shifted_meas)

theorem left_marginal (t : Triple) (b : ℝ) {J : H0 → Perimeter} (hJ : Measurable J) :
    (leftLaw t b hJ).map Prod.fst =
      ((constantLaw b).prod (source b)).map (readPair J) := by
  apply Measure.ext_of_lintegral
  intro F hF
  have hr : Measurable (fun x => F (readPair J x)) := hF.comp (readPair_meas hJ)
  rw [lintegral_map hF measurable_fst,lintegral_map hF (readPair_meas hJ),
    lintegral_prod _ hr.aemeasurable,
    left_integral t b hJ (F := fun z => F z.1) (hF.comp measurable_fst)]
  apply lintegral_congr
  intro c
  have hg : Measurable (fun x : DiskPair => (localCode x.1,x.2)) :=
    (measurable_localCode.comp measurable_fst).prodMk measurable_snd
  rw [← lintegral_map hF measurable_fst,orderedLocal_fst,lintegral_map hF hg]
  let H := fun x : DiskPair => F (localCode x.1,x.2)
  have hH : Measurable H := hF.comp hg
  change (∫⁻ x, H x ∂(sliceLaw b c hJ).toMeasure) = _
  rw [sliceLaw,ProbabilityMeasure.toMeasure_map,lintegral_map hH
    ((record_measurable hJ).comp (shifted_meas.comp
      ((measurable_const (a := c)).prodMk measurable_id')))]
  rfl

def separate (z : Sample) : HarmonicSample × TwoCharge.Seq := ((z.2,z.1.2),z.1.1)

theorem separate_meas : Measurable separate :=
  (measurable_snd.prodMk (measurable_snd.comp measurable_fst)).prodMk
    (measurable_fst.comp measurable_fst)

theorem separate_law (b : ℝ) :
    (reference 1 b).map separate = ((constantLaw b).prod (source b)).prod (source 1) := by
  have ha := Measure.map_prod_map ((source b).prod (constantLaw b)) (source 1)
    measurable_swap measurable_id
  rw [Measure.prod_swap,Measure.map_id] at ha
  rw [ha,← Measure.prod_swap (μ := source 1) (ν := (source b).prod (constantLaw b)),
    ← Measure.prodAssoc_prod,Measure.map_map measurable_swap MeasurableEquiv.prodAssoc.measurable,
    Measure.map_map (measurable_swap.prodMap measurable_id)
      (measurable_swap.comp MeasurableEquiv.prodAssoc.measurable)]
  rfl

def addBulk (p : ℝ) (z : Pair × H0) : Pair :=
  (z.1.1 + (1/p) • localCode z.2,z.1.2)

theorem addBulk_meas (p : ℝ) : Measurable (addBulk p) :=
  ((measurable_fst.comp measurable_fst).add
    (measurable_const.smul (measurable_localCode.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_fst)

def fullPair (B : SmoothBasis) (J : H0 → Perimeter) (w : H0) : Pair :=
  (localCode w,J (extractHarmonic B.e w))

/-- Forgetting the three marks and adding an independent zero-boundary
Gaussian recovers the full local Weyl field jointly with its readout. -/
theorem restore_disk (B : SmoothBasis) {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    (t : Triple) {J : H0 → Perimeter} (hJ : Measurable J) :
    (((leftLaw t b hJ).map Prod.fst).prod (gaussianLaw B.e).toMeasure).map (addBulk p) =
      (diskLaw B p b).map (fullPair B J) := by
  have hm : Measurable (fullPair B J) :=
    measurable_localCode.prodMk (hJ.comp (measurable_extractHarmonic B.e))
  have hg : (gaussianLaw B.e).toMeasure = (source 1).map (field id (bulk B.e)) := rfl
  have hf := (readPair_meas hJ).prodMap (measurable_field id (bulk B.e))
  rw [left_marginal,hg,Measure.map_prod_map _ _ (readPair_meas hJ)
      (measurable_field id (bulk B.e)),← separate_law,
    Measure.map_map hf separate_meas,Measure.map_map (addBulk_meas p) (hf.comp separate_meas),
    ← (coupled_law B hp b).map_eq,Measure.map_map hm (coupled_law B hp b).measurable]
  apply Measure.map_congr
  filter_upwards [coupled_bulk B p b,coupled_extract B hp hb] with z hz he
  apply Prod.ext
  · change localCode (residual z) + (1/p) • localCode (field id (bulk B.e) z.1.1) =
      localCode (coupled B p z)
    rw [hz,map_add,map_smul]
  · exact congrArg J he.symm

end Restoration

section Right
attribute [local instance] perimeter_countable perimeter_pseudo

open ProbabilityTheory

/-- Parameters after parametrizing the change of chart by the preimages
of the three target marks. The first coordinate is the rescaled length. -/
abbrev Parameters := ℝ × Triple

def box (n : ℕ) : Set Parameters :=
  Icc (radius n)⁻¹ (radius n) ×ˢ {p : Triple | (radius n)⁻¹ ≤ spacing (marks p)}

theorem box_compact (t : Triple) (n : ℕ) : IsCompact (box n) :=
  isCompact_Icc.prod (compact_separated t (inv_pos.mpr (radius_pos n)))

theorem box_positive {n : ℕ} {u : Parameters} (hu : u ∈ box n) : 0 < u.1 :=
  (inv_pos.mpr (radius_pos n)).trans_le hu.1.1

theorem box_power_bound (n : ℕ) :
    ∃ M : ℝ, ∀ u ∈ box n, ∀ r ∈ Icc (-4:ℝ) (-2), ‖u.1 ^ r‖ ≤ M := by
  let S := Icc (radius n)⁻¹ (radius n) ×ˢ Icc (-4:ℝ) (-2)
  have hs : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hc : ContinuousOn (fun x : ℝ × ℝ => ‖x.1 ^ x.2‖) S := by
    apply ContinuousOn.norm
    exact continuousOn_fst.rpow continuousOn_snd fun x hx =>
      Or.inl ((inv_pos.mpr (radius_pos n)).trans_le hx.1.1).ne'
  obtain ⟨M,hM⟩ := (hs.image_of_continuousOn hc).bddAbove
  exact ⟨M,fun u hu r hr => hM ⟨(u.1,r),⟨hu.1,hr⟩,rfl⟩⟩

/-- A right-hand slice carries the stated perimeter and the inverse marks. -/
def atParameters (u : Parameters) (ρ : ProbabilityMeasure State) : Prop :=
  ∀ᵐ z ∂ρ.toMeasure, mass z = u.1 ∧ z.2 = u.2

theorem outside_box {n : ℕ} {u : Parameters} (hu : u ∉ box n)
    {ρ : ProbabilityMeasure State} (ha : atParameters u ρ) (f : State →ᵇ ℝ) :
    (∫ z, window n f z ∂ρ.toMeasure) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [ha] with z hz
  have he : chi n z = 0 := by
    by_contra h
    obtain ⟨_,hl,hm⟩ := chi_support h
    exact hu ⟨hz.1 ▸ hl,hz.2 ▸ hm⟩
  change chi n z * f z = 0
  rw [he,zero_mul]

theorem right_bound (n : ℕ) (f : State →ᵇ ℝ) (ρ : ProbabilityMeasure State) :
    ‖∫ z, window n f z ∂ρ.toMeasure‖ ≤ ‖f‖ := by
  simpa only [Measure.real,measure_univ,ENNReal.toReal_one,one_mul,mul_one] using
    norm_integral_le_of_norm_le_const (μ := ρ.toMeasure) (ae_of_all _ (window_bound n f))

theorem right_meas (n : ℕ) (f : State →ᵇ ℝ)
    {P : Parameters → ProbabilityMeasure State} (hm : Measurable P) :
    Measurable (fun u => ∫ z, window n f z ∂(P u).toMeasure) := by
  let K : Kernel Parameters State := ⟨fun u => (P u).toMeasure,measurable_subtype_coe.comp hm⟩
  exact ((window n f).continuous.stronglyMeasurable.integral_kernel (κ := K)).measurable

end Right

section RightLimit
attribute [local instance] perimeter_countable perimeter_pseudo

def rightTest (π : Measure Parameters) (n : ℕ) (f : State →ᵇ ℝ)
    (r : ℝ) (P : Parameters → ProbabilityMeasure State) :=
  ∫ u, u.1 ^ r * (∫ z, window n f z ∂(P u).toMeasure) ∂π

/-- Dominated convergence on the right after the change of length.
Only finiteness on the separated compact parameter sets is used.
In application π is positive Lebesgue length times the chart measure. -/
theorem right_limit (π : Measure Parameters) (n : ℕ) (f : State →ᵇ ℝ)
    (hπ : π (box n) < ⊤) (hp : ∀ᵐ u ∂π, 0 < u.1)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 (-3)))
    {P : ℕ → Parameters → ProbabilityMeasure State} {Q : Parameters → ProbabilityMeasure State}
    (hm : ∀ i, Measurable (P i))
    (ha : ∀ i, ∀ᵐ u ∂π, atParameters u (P i u))
    (ht : ∀ᵐ u ∂π, Tendsto (fun i => P i u) atTop (𝓝 (Q u))) :
    Tendsto (fun i => rightTest π n f (r i) (P i)) atTop (𝓝 (rightTest π n f (-3) Q)) := by
  obtain ⟨M,hM⟩ := box_power_bound n
  have hbox : MeasurableSet (box n) := measurableSet_Icc.prod
    (measurableSet_le measurable_const (spacing_cont.comp marks_cont).measurable)
  refine tendsto_integral_filter_of_dominated_convergence
    ((box n).indicator (fun _ => M * ‖f‖)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun i =>
      ((measurable_fst.pow_const (r i)).mul (right_meas n f (hm i))).aestronglyMeasurable
  · filter_upwards [hr.eventually (Icc_mem_nhds (by norm_num : (-4:ℝ) < -3)
      (by norm_num : (-3:ℝ) < -2))] with i hi
    filter_upwards [ha i] with u hu
    by_cases h : u ∈ box n
    · rw [indicator_of_mem h,norm_mul]
      exact mul_le_mul (hM u h _ hi) (right_bound n f (P i u)) (norm_nonneg _)
        ((norm_nonneg _).trans (hM u h _ hi))
    · rw [indicator_of_notMem h,outside_box h hu,mul_zero,norm_zero]
  · exact (integrable_indicator_iff hbox).mpr (integrableOn_const hπ.ne)
  · filter_upwards [ht,hp] with u hu hpos
    exact (tendsto_const_nhds.rpow hr (Or.inl hpos.ne')).mul
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hu (window n f))

theorem exponent_limit {β : ℕ → ℝ} (hβ : Tendsto β atTop (𝓝 2)) :
    Tendsto (fun i => -(2 + 4 / β i ^ 2)) atTop (𝓝 (-3)) := by
  have h := ((tendsto_const_nhds (x := (2:ℝ))).add
    ((tendsto_const_nhds (x := (4:ℝ))).div (hβ.pow 2) (by norm_num))).neg
  norm_num at h ⊢
  exact h

theorem compact_parameter_mass (t : Triple) (π : Measure Parameters)
    [IsLocallyFiniteMeasure π] (n : ℕ) : π (box n) < ⊤ :=
  (box_compact t n).measure_lt_top

end RightLimit

section RightLaw
attribute [local instance] perimeter_countable perimeter_pseudo

open ProbabilityTheory

def powerWeight (r : ℝ) (u : Parameters) := ENNReal.ofReal (u.1 ^ r)

theorem powerWeight_meas (r : ℝ) : Measurable (powerWeight r) :=
  (measurable_fst.pow_const r).ennreal_ofReal

def family {P : Parameters → ProbabilityMeasure State} (hm : Measurable P) :
    Kernel Parameters State :=
  ⟨fun u => (P u).toMeasure,measurable_subtype_coe.comp hm⟩

instance family_markov {P : Parameters → ProbabilityMeasure State} (hm : Measurable P) :
    IsMarkovKernel (family hm) := ⟨fun u => (P u).property⟩

def rightLaw (π : Measure Parameters) (r : ℝ)
    {P : Parameters → ProbabilityMeasure State} (hm : Measurable P) :=
  family hm ∘ₘ π.withDensity (powerWeight r)

variable {P : Parameters → ProbabilityMeasure State} (hm : Measurable P)
    {π : Measure Parameters} (hp : ∀ᵐ u ∂π, 0 < u.1)
    (ha : ∀ᵐ u ∂π, atParameters u (P u))

include hp in
theorem right_nonzero [NeZero π] (r : ℝ) : NeZero (rightLaw π r hm) := by
  constructor
  intro he
  have hz : rightLaw π r hm univ = 0 := by rw [he]; rfl
  rw [rightLaw,Measure.bind_apply MeasurableSet.univ (family hm).aemeasurable] at hz
  simp only [measure_univ,lintegral_const,one_mul] at hz
  have hac : π ≪ π.withDensity (powerWeight r) :=
    withDensity_absolutelyContinuous' (powerWeight_meas r).aemeasurable
      (hp.mono fun u hu => (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hu r)).ne')
  exact NeZero.ne (π univ) (hac hz)

include hp ha in
theorem right_positive (r : ℝ) : ∀ᵐ z ∂rightLaw π r hm, 0 < mass z := by
  apply Measure.ae_comp_of_ae_ae (measurableSet_lt measurable_const mass_cont.measurable)
  apply (withDensity_absolutelyContinuous π (powerWeight r)).ae_le
  filter_upwards [hp,ha] with u hu hh
  exact hh.mono fun z hz => hz.1.symm ▸ hu

include ha in
theorem right_finite (n : ℕ) (hπ : π (box n) < ⊤) :
    IsFiniteMeasure (localized (rightLaw π (-3) hm) n) := by
  obtain ⟨M,hM⟩ := box_power_bound n
  have hbox : MeasurableSet (box n) := measurableSet_Icc.prod
    (measurableSet_le measurable_const (spacing_cont.comp marks_cont).measurable)
  let g : State → ℝ≥0∞ := fun z => ENNReal.ofReal (chi n z)
  have hg : Measurable g := (chi_cont n).measurable.ennreal_ofReal
  have hG : Measurable (fun u => ∫⁻ z, g z ∂family hm u) := hg.lintegral_kernel
  constructor
  rw [localized,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,rightLaw,
    Measure.lintegral_bind (family hm).aemeasurable hg.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (powerWeight_meas _) hG]
  have hb : (∫⁻ u, (box n).indicator (fun _ => ENNReal.ofReal M) u ∂π) < ⊤ := by
    rw [lintegral_indicator hbox,setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hπ
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hb
  filter_upwards [ha] with u hu
  rw [Pi.mul_apply]
  by_cases h : u ∈ box n
  · rw [indicator_of_mem h]
    have hle : (∫⁻ z, g z ∂family hm u) ≤ 1 := by
      refine le_trans (lintegral_mono (g := fun _ => (1 : ℝ≥0∞)) fun z => ?_) (by simp)
      exact (ENNReal.ofReal_le_ofReal (chi_bounds n z).2).trans_eq ENNReal.ofReal_one
    have hx : u.1 ^ (-3:ℝ) ≤ M := (le_abs_self _).trans (hM _ h _ (by norm_num))
    exact (mul_le_of_le_one_right (by simp) hle).trans (ENNReal.ofReal_le_ofReal hx)
  · rw [indicator_of_notMem h]
    have hz : (∫⁻ z, g z ∂family hm u) = 0 := by
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [hu] with z hz
      have he : chi n z = 0 := by
        by_contra hc
        exact h ⟨hz.1 ▸ (chi_support hc).2.1,hz.2 ▸ (chi_support hc).2.2⟩
      simp [g,he]
    rw [hz,mul_zero]

include hp ha in
theorem right_localized [SFinite π] (n : ℕ) (hπ : π (box n) < ⊤) (f : State →ᵇ ℝ) :
    (∫ z, f z ∂localized (rightLaw π (-3) hm) n) = rightTest π n f (-3) P := by
  letI := right_finite hm ha n hπ
  have hi := window_integrable (rightLaw π (-3) hm) n f
  rw [window_integral]
  rw [rightLaw,Measure.comp_eq_comp_const_apply] at hi ⊢
  rw [Kernel.integral_comp hi,Kernel.const_apply,
    integral_withDensity_eq_integral_toReal_smul (powerWeight_meas _)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hp] with u hu
  rw [powerWeight,ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hu _).le,smul_eq_mul]
  rfl

end RightLaw

section Passage
attribute [local instance] perimeter_countable perimeter_pseudo

open SequenceLaw ModeChange

theorem parameters_closed {u : Parameters} {μ : ℕ → ProbabilityMeasure State}
    {ν : ProbabilityMeasure State} (h : Tendsto μ atTop (𝓝 ν))
    (hs : ∀ i, atParameters u (μ i)) : atParameters u ν := by
  let S := {z : State | mass z = u.1 ∧ z.2 = u.2}
  have hc : IsClosed S := (isClosed_eq mass_cont continuous_const).inter
    (isClosed_eq continuous_snd continuous_const)
  have hz (i : ℕ) : (μ i).toMeasure Sᶜ = 0 := ae_iff.mp (hs i)
  have ht := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hc.isOpen_compl
  simp only [hz,liminf_const] at ht
  exact ae_iff.mpr (le_antisymm ht bot_le)

/-- The last limiting argument of Appendix B. The joint marking,
cutoffs, limit of the proportionality constants, removal of the cutoffs and
Gaussian restoration are conclusions. The subcritical tests, shift laws,
centered chaos limit and fixed-parameter convergence are explicit inputs. -/
theorem critical_passage
    (t : Triple) {β : ℕ → ℝ} (hb : ∀ i, 0 < β i) (hβ : Tendsto β atTop (𝓝 2))
    (k : ℕ → ℝ≥0) {J : ℕ → H0 → Perimeter} {K : H0 → Perimeter}
    (hJ : ∀ i, Measurable (J i)) (hK : Measurable K)
    (hj : ∀ i, ShiftLaw (boundaryCharge (β i)) (speed (boundaryCharge (β i)) (β i)) (J i))
    (hk : ShiftLaw 2 2 K)
    (h : CriticalLength.InProbability (source 1)
      (fun i y => dilate (k i) (J i (common (boundaryCharge (β i)) 0 y)))
      (fun y => K (common 2 0 y)))
    (ha : ∀ᵐ y ∂source 1, finite (K (common 2 0 y)) ≠ 0 ∧
      NoAtoms (finite (K (common 2 0 y))).toMeasure)
    (π : Measure Parameters) [SFinite π] [NeZero π] [IsLocallyFiniteMeasure π]
    (hp : ∀ᵐ u ∂π, 0 < u.1)
    {P : ℕ → Parameters → ProbabilityMeasure State} {Q : Parameters → ProbabilityMeasure State}
    (hm : ∀ i, Measurable (P i)) (hq : Measurable Q)
    (hu : ∀ i, ∀ᵐ u ∂π, atParameters u (P i u))
    (ht : ∀ᵐ u ∂π, Tendsto (fun i => P i u) atTop (𝓝 (Q u)))
    (C : ℕ → ℝ)
    (he : ∀ i n f, leftTest t n f (boundaryCharge (β i))
      ((continuous_dilate (k i)).measurable.comp (hJ i)) =
      (C i * (k i : ℝ) ^ (2 * boundaryCharge (β i) / β i)) *
        rightTest π n f (-(2 + 4 / β i ^ 2)) (P i)) :
    ∃ a : ℝ, 0 < a ∧
      Tendsto (fun i => C i * (k i : ℝ) ^ (2 * boundaryCharge (β i) / β i)) atTop (𝓝 a) ∧
      leftLaw t 2 hK = ENNReal.ofReal a • rightLaw π (-3) hq ∧
      ∀ (B : SmoothBasis) (p : ℝ), 0 < p →
        (diskLaw B p 2).map (fullPair B K) = ENNReal.ofReal a •
          ((((rightLaw π (-3) hq).map Prod.fst).prod (gaussianLaw B.e).toMeasure).map
            (addBulk p)) := by
  have hd : (0:ℝ) < 2 := by norm_num
  have hv : ∀ᵐ u ∂π, atParameters u (Q u) := by
    filter_upwards [ht,ae_all_iff.mpr hu] with u hh hsu
    exact parameters_closed hh hsu
  letI := left_nonzero t hd hK
  letI := right_nonzero hq hp (-3)
  let L := fun i n f => leftTest t n f (boundaryCharge (β i))
    ((continuous_dilate (k i)).measurable.comp (hJ i))
  let R := fun i n f => rightTest π n f (-(2 + 4 / β i ^ 2)) (P i)
  have hl (n : ℕ) (f : State →ᵇ ℝ) : Tendsto (fun i => L i n f) atTop
      (𝓝 (∫ z, f z ∂localized (leftLaw t 2 hK) n)) := by
    have hh := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
      (critical_left t n hb hβ k hJ hK hj hk h ha) f
    change Tendsto (fun i => ∫ z, f z ∂localized (leftLaw t (boundaryCharge (β i))
      ((continuous_dilate (k i)).measurable.comp (hJ i))) n) atTop
        (𝓝 (∫ z, f z ∂localized (leftLaw t 2 hK) n)) at hh
    simp_rw [fun i => left_localized t (charge_positive (hb i))
      ((continuous_dilate (k i)).measurable.comp (hJ i)) n f] at hh
    exact hh
  have hr (n : ℕ) (f : State →ᵇ ℝ) : Tendsto (fun i => R i n f) atTop
      (𝓝 (∫ z, f z ∂localized (rightLaw π (-3) hq) n)) := by
    rw [right_localized hq hp hv n (compact_parameter_mass t π n)]
    exact right_limit π n f (compact_parameter_mass t π n) hp (exponent_limit hβ) hm hu ht
  obtain ⟨a,ha₀,hal,heq⟩ := single_normalization _ _
    (left_positive t hd hK hk ha) (right_positive hq hp hv (-3))
    (left_finite t hd hK) (fun n => right_finite hq hv n (compact_parameter_mass t π n))
    (fun i => C i * (k i : ℝ) ^ (2 * boundaryCharge (β i) / β i)) L R he hl hr
  refine ⟨a,ha₀,hal,heq,?_⟩
  intro B p hpos
  rw [← restore_disk B hpos hd t hK]
  exact forget_restore _ heq B p

end Passage

end DiskDet.CriticalLocalization
end

end
