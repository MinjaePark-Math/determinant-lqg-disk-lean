import DiskDet.RadialInsertionBound
import DiskDet.MarkObstruction
import DiskDet.ChartLimit
import DiskDet.MarkedRadialMoments
import DiskDet.ModeCutoffLength
import DiskDet.ModeChangeParameters
import DiskDet.TranslationDensity

/-! ## RadialNonconcentration -/
section
/-! # A contradiction from vanishing marked second distance at a single exponent -/
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 170000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local instance bCountM : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

def distanceFactor (N : ℕ) :=
  ENNReal.ofReal (((Real.exp (-(N:ℝ))/2)^2)⁻¹)

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {f : X → Ω} {ξ : X → B}

def distCost (f : X → Ω) (ξ : X → B) (a : ℝ) (n : ℕ) (x : X) (z : B) :=
  Wt a n (f x) z * ENNReal.ofReal (‖(ξ x).val - z.val‖ ^ 2)

omit [MeasurableSpace X] in
theorem point_split (f : X → Ω) (ξ : X → B) (a : ℝ) (N n : ℕ) (x : X) (z : B) :
    truncW a N n (f x) z ≤ nearW f ξ a N n x z + distanceFactor N * distCost f ξ a n x z := by
  unfold nearW
  split
  · exact le_self_add
  · rename_i h
    rw [zero_add,distCost,mul_left_comm]
    have e : 1 ≤ distanceFactor N * ENNReal.ofReal (‖(ξ x).val - z.val‖ ^ 2) := by
      rw [distanceFactor,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      rw [one_le_inv_mul₀ (by positivity)]
      exact pow_le_pow_left₀ (by positivity) (le_of_not_ge h) _
    exact (trunc_le _ _ _ _ _).trans (le_mul_of_one_le_right' e)

theorem mass_inequality (hf : MeasurePreserving f P Pstd) (hx : Measurable ξ)
    {a : ℝ} (ha : 0 < a) (hu : a < 2) {N n : ℕ} (hn : N ≤ n)
    {d : ℝ≥0∞} (h : ∀ z, (∫⁻ x, distCost f ξ a n x z ∂P) ≤ d) :
    1 ≤ energy a N + ENNReal.ofReal (1/4) + (distanceFactor N * d + tailLoss a N) := by
  have hm := nearW_meas hf.measurable hx a N n
  have hi (z : B) : 1 ≤ (∫⁻ x, nearW f ξ a N n x z ∂P) +
      (distanceFactor N * d + tailLoss a N) := by
    have ht := mean_trunc ha hu N n z
    rw [← hf.lintegral_comp (slice_meas (trunc_meas a N n) z)] at ht
    rw [← add_assoc]
    refine ht.trans (add_le_add ?_ le_rfl)
    refine (lintegral_mono (fun x => point_split f ξ a N n x z)).trans ?_
    rw [lintegral_add_left (slice_meas hm z),
      lintegral_const_mul' _ _ (show distanceFactor N ≠ ∞ from ENNReal.ofReal_ne_top)]
    exact add_le_add le_rfl (mul_le_mul' le_rfl (h z))
  have hi' := lintegral_mono (μ := mCircle) hi
  rw [lintegral_const,measure_univ,mul_one,lintegral_add_left (hm.lintegral_prod_left (μ := P)),
    lintegral_const,measure_univ,mul_one,← lintegral_lintegral_swap hm.aemeasurable] at hi'
  exact hi'.trans (add_le_add (near_mean hf hx ha hu hn) le_rfl)

theorem no_concentration (hf : MeasurePreserving f P Pstd) (hx : Measurable ξ)
    {a : ℝ} (ha : 0 < a) (hu : a < 2)
    {d : ℕ → ℝ≥0∞} (hd : Tendsto d atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ z, (∫⁻ x, distCost f ξ a n x z ∂P) ≤ d n) : False := by
  have H (N : ℕ) : 1 ≤ energy a N + ENNReal.ofReal (1/4) + tailLoss a N := by
    have ht : Tendsto (fun n => distanceFactor N * d n) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hd
        (show (0:ℝ≥0∞) ≠ 0 ∨ distanceFactor N ≠ ∞ from Or.inr ENNReal.ofReal_ne_top)
    have e := ge_of_tendsto ((tendsto_const_nhds (x := energy a N + ENNReal.ofReal (1/4))).add
      (ht.add (tendsto_const_nhds (x := tailLoss a N)))) (show ∀ᶠ n in atTop, 1 ≤
        energy a N + ENNReal.ofReal (1/4) + (distanceFactor N * d n + tailLoss a N) from by
          filter_upwards [eventually_ge_atTop N,h] with n hn he
          exact mass_inequality hf hx ha hu hn he)
    simpa only [zero_add] using e
  have h' := ge_of_tendsto (((energy_zero ha hu).add
    (tendsto_const_nhds (x := ENNReal.ofReal (1/4)))).add (tail_zero ha hu)) (Eventually.of_forall H)
  rw [zero_add,add_zero,← ENNReal.ofReal_one,ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h'
  norm_num at h'
end DiskDet.TripleAction

end
end

/-! ## BoundaryThreshold -/
section
/-! # Necessity in Theorem 1.7 by truncated one- and two-point estimates

This argument uses no convergence theorem for multiplicative chaos.
A putative mark forces concentration at every exponent strictly above
the boundary charge and below two. The truncated kernels forbid it.
-/
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
open Sobolev MobiusChart
set_option maxHeartbeats 250000

theorem boundary_threshold (t : Triple) (B : SmoothBasis) {p b : ℝ}
    (hp : 0 < p) (hb : 0 < b)
    (h : Marked (localLaw B p b) (change t) (inverseEdge t)) : 2 ≤ b := by
  by_contra! hsmall
  obtain ⟨a,hba,ha⟩ := exists_between hsmall
  obtain ⟨J,hJ,hinv⟩ := h
  have hf0 : MeasurePreserving Prod.fst J (localLaw B p b) := ⟨measurable_fst,hJ⟩
  let k := (chargeMass b)⁻¹
  let c := fun x : LocalDual × Boundary => offset B p b x.1
  let P := k • J.restrict {x | 0 < c x}
  have hc : Measurable c := (offset_meas B p b).comp measurable_fst
  have hr : MeasurePreserving Prod.fst P (positiveLaw B p b) :=
    (hf0.restrict_preimage (measurableSet_lt measurable_const (offset_meas B p b))).smul_measure k
  haveI : IsProbabilityMeasure P := by
    constructor
    have h1 := (positive_prob B hp hb).measure_univ
    rw [← hr.map_eq,Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ] at h1
    exact h1
  have hrot : RotationInvariant P Prod.snd := by
    apply rotation_restrict measurable_snd J k c hc rfl
    intro u hu
    obtain ⟨g,hg,hx⟩ := offset_rotation t B hp hb u hu
    exact ⟨_,hinv g,hf0.quasiMeasurePreserving.ae hg,ae_of_all _ fun x => hx x.2⟩

  let f := fun x : LocalDual × Boundary => (readH B p b x.1).1
  have hf : MeasurePreserving f P Pstd := (positive_source B hp hb).comp hr
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (bound a b n)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
      ((bound_tendsto hba ha).comp tendsto_natCast_atTop_atTop)
  apply no_concentration hf (ξ := Prod.snd) measurable_snd (hb.trans hba) ha ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  intro z
  have hm : Measurable (fun x => level n (f x) z) :=
    (slice_meas (radial_measurable (radiusAt n)) z).comp hf.measurable
  have he : P.map (fun x => level n (f x) z) = gaussianReal 0 (2*(n:ℝ)).toNNReal := by
    have hg : Measurable (fun x => level n x z) :=
      slice_meas (radial_measurable (radiusAt n)) z
    refine Eq.trans ?_ (level_law n z)
    rw [← hf.map_eq,Measure.map_map hg hf.measurable]
    rfl
  apply radial_estimate (P := P) hba ha (hb.trans hba).le (r_nonneg n) (Nat.cast_nonneg n)
    Prod.snd z hm he
  obtain ⟨g,hg,hx⟩ := offset_translation t B hp hb (radiusAt n) n (r_pos hn) (r_lt n) (r_time n) z
  exact mark_bound measurable_snd hrot J k c hc rfl hb (r_nonneg n) (r_lt n) (r_time n)
    (fun x => level n (f x) z) z _ (hinv g) (hf0.quasiMeasurePreserving.ae hg)
    (ae_of_all _ fun x => hx x.2)

theorem uniform_threshold (t : Triple) (B : SmoothBasis) {p b : ℝ}
    (hp : 0 < p) (hb : 0 < b) {δ : Measure (Surface t)} (h : uniformDisk t (localLaw B p b) δ) :
    2 ≤ b := by
  letI := local_sigma B hp hb
  exact boundary_threshold t B hp hb (mark_disk t h)
end DiskDet.TripleAction

end
end

/-! ## OrdinaryEmbedding -/
section
/-! # The role of the ordinary subcritical identity in Appendix B

We isolate the equal-charge input from the genuinely near-critical
inputs. This file does not assume any uniform formula at criticality,
or at unequal charges, or any a priori convergence of the constants.
-/
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction
open MobiusChart CriticalLocalization PerimeterDraw Sobolev UniformEmbedding
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
attribute [local instance] perimeter_countable perimeter_pseudo
open ModeChange NearCritical SequenceLaw TwoCharge
attribute [local instance] ModeChange.TranslationTail.boundarySecondCountable
  ModeChange.TranslationTail.boundaryBorel


def DiskConclusions (t : Triple) (β C : ℝ) (ν : ProbabilityMeasure Chart)
    (J : H0 → Perimeter) : Prop :=
  MarkedFormula t β C ν J ∧ JointFormula t β C ν J ∧
  ∀ (B A : SmoothBasis) (p : ℝ), 0 < p →
    let L := localLaw B p (boundaryCharge β)
    let δ := (perimeterLaw C (2 + 4/β^2)).bind (surfaceLaw t A p β ν)
    SigmaFinite δ ∧ uniformDisk t L δ ∧ (∀ δ', uniformDisk t L δ' → δ' = δ) ∧
      Marked L (change t) (inverseEdge t)

theorem consequences (t : Triple) {β C : ℝ} (hb : 0 < β)
    {ν : ProbabilityMeasure Chart} {J : H0 → Perimeter}
    (h : MarkedFormula t β C ν J) : DiskConclusions t β C ν J := by
  have hj := forget_marks h
  refine ⟨h,hj,?_⟩
  intro B A p hp
  obtain ⟨hs,hu,he⟩ := unique_mixture t B A hp hb hj
  exact ⟨hs,hu,he,marked_local t B A hp hb hj⟩

theorem ordinary_embedding (t : Triple) (B : SmoothBasis) {β C : ℝ}
    (hb : 0 < β) {ν : ProbabilityMeasure Chart}
    (hh : ∀ᵐ z ∂ν.toMeasure, LocalHarmonic z.1)
    (hd : ∀ᵐ z ∂ν.toMeasure, NoAtoms z.2.toMeasure)
    {J : H0 → Perimeter} (hJ : Measurable J)
    (he : OneCharge t B (boundaryCharge β) β C ν J) :
    DiskConclusions t β C (representative t (weyl_meas t) β ν) J :=
  consequences t hb (all_from_one t B (charge_positive hb) hb hh hd hJ he).1

theorem ordinary_limit (B₀ : SmoothBasis) (t : Triple)
    {β : ℕ → ℝ} (hb : ∀ i, 0 < β i) (hsub : ∀ i, β i < 2) (hβ : Tendsto β atTop (𝓝 2))
    {J : ℕ → H0 → Perimeter} {K : H0 → Perimeter}
    (hJ : ∀ i, Measurable (J i)) (hK : Measurable K)
    (hj : ∀ i, ShiftLaw (boundaryCharge (β i)) (speed (boundaryCharge (β i)) (β i)) (J i))
    (hk : ShiftLaw 2 2 K)
    (h : CriticalLength.InProbability (source 1)
      (fun i y => dilate (criticalScale (β i)) (J i (common (boundaryCharge (β i)) 0 y)))
      (fun y => K (common 2 0 y)))
    (ha : ∀ᵐ y ∂source 1, finite (K (common 2 0 y)) ≠ 0 ∧
      NoAtoms (finite (K (common 2 0 y))).toMeasure)
    {ρ : ℕ → ProbabilityMeasure Chart} {μ : ProbabilityMeasure Chart}
    (hd : ∀ i, ∀ᵐ z ∂(ρ i).toMeasure, NoAtoms z.2.toMeasure)
    (hh : ∀ i, ∀ᵐ z ∂(ρ i).toMeasure, LocalHarmonic z.1)
    (hl : Tendsto (fun i => combined B₀ localCode
      (centered (β i) (criticalScale (β i)) (representative t (weyl_meas t) (β i) (ρ i)))) atTop (𝓝 μ))
    (C : ℕ → ℝ) (hC : ∀ i, 0 < C i)
    (he : ∀ i, OneCharge t B₀ (boundaryCharge (β i)) (β i) (C i) (ρ i) (J i)) :
    ∃ (ν : ProbabilityMeasure Chart) (a : ℝ), 0 < a ∧
      μ = combined B₀ localCode ν ∧ (∀ᵐ z ∂ν.toMeasure, LocalHarmonic z.1) ∧
      Tendsto (fun i => C i * (criticalScale (β i) : ℝ) ^
        (2 * boundaryCharge (β i) / β i)) atTop (𝓝 a) ∧
      leftLaw t 2 hK = criticalMixture t (weyl_meas t) ν a ∧
      DiskConclusions t 2 a ν K := by
  obtain ⟨ν,a,ha',heq,hν,ht,hm,hfull,_⟩ := full_limit B₀ t hb hsub hβ hJ hK hj hk h ha
    hd hh hl C hC (fun i =>
      ordinary_harmonic t B₀ (charge_positive (hb i)) (hb i) (hh i) (hJ i) (he i))
  exact ⟨ν,a,ha',heq,hν,ht,hm,consequences t (by norm_num) hfull⟩
end DiskDet.TripleAction

end
end

/-! ## ChartDisintegration -/
section
/-! # Inverting the marked mixture

For positive perimeter the embedding is reversible on every input.
In particular the harmonic law in the three-point chart is identifiable
without a regular conditional probability on the quotient space.
-/
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction
open MobiusChart CriticalLocalization PerimeterDraw Sobolev UniformEmbedding
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
attribute [local instance] perimeter_countable perimeter_pseudo
open ModeChange NearCritical SequenceLaw TwoCharge
attribute [local instance] ModeChange.TranslationTail.boundarySecondCountable
  ModeChange.TranslationTail.boundaryBorel


theorem push_id (t : Triple) (ν : Perimeter) : push t t ν = ν := by
  have h : circle t t = id := by
    funext z
    exact Subtype.ext (same t (rim z).property.le)
  change (finite ν).map (circle t t) = finite ν
  rw [h]
  apply Subtype.ext
  exact Measure.map_id

theorem push_reverse (t g : Triple) (ν : Perimeter) :
    push (pre t t g) t (push g t ν) = ν := by
  rw [push_factor,push_id,push_chain,push_id]

theorem scaled_mass (ν : ProbabilityMeasure BoundaryPoint) (L : ℝ≥0) :
    (L • ν.toFiniteMeasure).mass = L := by
  rw [FiniteMeasure.mass,FiniteMeasure.smul_apply,smul_eq_mul]
  exact (congrArg (L * ·) ν.mass_toFiniteMeasure).trans (mul_one L)

theorem scaled_unit (ν : ProbabilityMeasure BoundaryPoint) {L : ℝ≥0} (hl : 0 < L) :
    (L • ν.toFiniteMeasure).normalize = ν := by
  let m := L • ν.toFiniteMeasure
  have e := m.self_eq_mass_smul_normalize
  rw [show m.mass = L from scaled_mass ν L] at e
  have h := congrArg (fun μ : FiniteMeasure BoundaryPoint => L⁻¹ • μ) e
  change L⁻¹ • (L • ν.toFiniteMeasure) = L⁻¹ • (L • m.normalize.toFiniteMeasure) at h
  rw [inv_smul_smul₀ hl.ne',inv_smul_smul₀ hl.ne'] at h
  exact Subtype.ext (congrArg (fun x : FiniteMeasure BoundaryPoint => x.toMeasure) h.symm)

def unchart (t : Triple) (β : ℝ) (s : State) : Record :=
  ((mass s, pre t t s.2),
    (boundaryCharge β • change t s.1.1 s.2 - (2 / β * Real.log (mass s)) • localCode oneImage,
      chartBoundary t (s.2,s.1.2)))

theorem unchart_meas (t : Triple) (β : ℝ) : Measurable (unchart t β) := by
  have h : Measurable (fun s : State => (s.1.1,s.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have h' : Measurable (fun s : State => (s.2,s.1.2)) :=
    measurable_snd.prodMk measurable_fst.snd
  have hm := mass_cont.measurable
  exact (hm.prodMk ((pre_cont t t).measurable.comp measurable_snd)).prodMk
    (((measurable_const.smul ((change_meas t).comp h)).sub
      ((measurable_const.mul hm.log).smul measurable_const)).prodMk
         ((chartBoundary_meas t).comp h'))

theorem unchart_embed (t g : Triple) {β L : ℝ} (hb : 0 < β) (hl : 0 < L) (x : Chart) :
    unchart t β (chartRecord t β ((L,g),x)) = ((L,g),x) := by
  have hm : mass (chartRecord t β ((L,g),x)) = L := by
    change ((finite (push g t (dilate L.toNNReal x.2.toFiniteMeasure))).mass : ℝ) = L
    rw [push_mass]
    exact (congrArg NNReal.toReal (scaled_mass x.2 L.toNNReal)).trans
      (Real.coe_toNNReal _ hl.le)
  unfold unchart
  rw [hm]
  refine Prod.ext (Prod.ext rfl (pre_swap t t g)) (Prod.ext ?_ ?_)
  · change boundaryCharge β • change t (change t
      ((1 / boundaryCharge β) • (x.1 + (2 / β * Real.log L) • localCode oneImage)) g)
        (pre t t g) - (2 / β * Real.log L) • localCode oneImage = x.1
    rw [change_inv,one_div,smul_inv_smul₀ (charge_positive hb).ne',add_sub_cancel_right]
  · change (finite (push (pre t t g) t
      (push g t (dilate L.toNNReal x.2.toFiniteMeasure)))).normalize = x.2
    rw [push_reverse]
    exact scaled_unit x.2 (Real.toNNReal_pos.mpr hl)

theorem recover_records (t : Triple) {β : ℝ} (hb : 0 < β) (C d : ℝ)
    (ν : ProbabilityMeasure Chart) :
    ((records t C d ν).map (chartRecord t β)).map (unchart t β) = records t C d ν := by
  have hL : ∀ᵐ L ∂perimeterLaw C d, 0 < L :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  have h : ∀ᵐ u ∂(perimeterLaw C d).prod (imageHaar t), 0 < u.1 :=
    Measure.quasiMeasurePreserving_fst.ae hL
  rw [Measure.map_map (unchart_meas t β) (record_meas t β)]
  refine Eq.trans (Measure.map_congr ?_) Measure.map_id
  unfold records
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with r hr
  exact unchart_embed t r.1.2 hb hr r.2

theorem critical_records (t : Triple) (ν : ProbabilityMeasure Chart) (C : ℝ) :
    (criticalMixture t (weyl_meas t) ν C).map (unchart t 2) = records t C 3 ν := by
  rw [critical_product,recover_records t two_pos]
end DiskDet.TripleAction

end
end

/-! ## ChartNormalization -/
section
/-! # The normalizing constant and unit law from a finite window

The window constrains the length and the embedding, leaving the
entire chart free. Its marked law gives both the normalizing constant
and the three-point chart by division by finite, positive masses.
-/
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction
open MobiusChart CriticalLocalization PerimeterDraw Sobolev UniformEmbedding
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
attribute [local instance] perimeter_countable perimeter_pseudo
open ModeChange NearCritical SequenceLaw TwoCharge
attribute [local instance] ModeChange.TranslationTail.boundarySecondCountable
  ModeChange.TranslationTail.boundaryBorel


def parameterWeight (t : Triple) (d : ℝ) :=
  (base (imageHaar t)).withDensity (powerWeight (-d))

theorem window_exists (t : Triple) (d : ℝ) :
    ∃ W, MeasurableSet W ∧ 0 < parameterWeight t d W ∧ parameterWeight t d W < ∞ := by
  letI := base_nonzero (imageHaar t)
  have ha : base (imageHaar t) ≪ parameterWeight t d :=
    withDensity_absolutelyContinuous' (powerWeight_meas _).aemeasurable
      ((base_positive _).mono fun u hu => (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hu _)).ne')
  have hp : 0 < parameterWeight t d univ :=
    pos_iff_ne_zero.mpr fun h => NeZero.ne (base (imageHaar t) univ) (ha h)
  letI : SigmaFinite (parameterWeight t d) :=
    SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  obtain ⟨W,hW,_,hw,hf⟩ := Measure.exists_subset_measure_lt_top MeasurableSet.univ hp
  exact ⟨W,hW,hw,hf⟩

def window (t : Triple) (β : ℝ) (W : Set Parameters) (A : Set Chart) :=
  unchart t β ⁻¹' (W ×ˢ A)

theorem window_mass (t : Triple) {β C : ℝ} (hb : 0 < β) (hc : 0 ≤ C)
    (d : ℝ) (ν : ProbabilityMeasure Chart) {W : Set Parameters} (hW : MeasurableSet W)
    {A : Set Chart} (hA : MeasurableSet A) :
    (records t C d ν).map (chartRecord t β) (window t β W A) =
      ENNReal.ofReal C * parameterWeight t d W * ν.toMeasure A := by
  rw [window,← Measure.map_apply (unchart_meas t β) (hW.prod hA),recover_records t hb,
    records,Measure.prod_prod,base_density _ hc,Measure.smul_apply]
  rfl

theorem window_unit (t : Triple) {β C : ℝ} (hb : 0 < β) (hc : 0 < C)
    (d : ℝ) (ν : ProbabilityMeasure Chart) {W : Set Parameters} (hW : MeasurableSet W)
    (hp : 0 < parameterWeight t d W) (hf : parameterWeight t d W < ∞)
    {A : Set Chart} (hA : MeasurableSet A) :
    let P := (records t C d ν).map (chartRecord t β)
    ν.toMeasure A = P (window t β W A) / P (window t β W univ) := by
  dsimp only
  rw [window_mass t hb hc.le d ν hW hA,window_mass t hb hc.le d ν hW MeasurableSet.univ,
    measure_univ,mul_one,mul_comm _ (ν.toMeasure A)]
  exact (ENNReal.mul_div_cancel_right (mul_ne_zero (ENNReal.ofReal_pos.mpr hc).ne' hp.ne')
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf).ne).symm

theorem chart_unique (t : Triple) {β C C' d : ℝ}
    (hb : 0 < β) (hc : 0 < C) (hc' : 0 < C')
    {ν ν' : ProbabilityMeasure Chart}
    (he : (records t C d ν).map (chartRecord t β) =
      (records t C' d ν').map (chartRecord t β)) :
    C = C' ∧ ν = ν' := by
  obtain ⟨W,hW,hw,hf⟩ := window_exists t d
  constructor
  · have h := congrArg (fun P : Measure State => P (window t β W univ)) he
    dsimp only at h
    rw [window_mass t hb hc.le d ν hW MeasurableSet.univ,
      window_mass t hb hc'.le d ν' hW MeasurableSet.univ,measure_univ,measure_univ,
      mul_one,mul_one,ENNReal.mul_left_inj hw.ne' hf.ne] at h
    exact (ENNReal.ofReal_eq_ofReal_iff hc.le hc'.le).mp h
  · apply Subtype.ext
    apply Measure.ext
    intro A hA
    exact (window_unit t hb hc d ν hW hw hf hA).trans
      (by rw [he]; exact (window_unit t hb hc' d ν' hW hw hf hA).symm)

theorem critical_unique (t : Triple) {C C' : ℝ} (hc : 0 < C) (hc' : 0 < C')
    {ν ν' : ProbabilityMeasure Chart}
    (he : criticalMixture t (weyl_meas t) ν C = criticalMixture t (weyl_meas t) ν' C') :
    C = C' ∧ ν = ν' := by
  rw [critical_product,critical_product] at he
  exact chart_unique t two_pos hc hc' he

theorem ordinary_records (t : Triple) (B : SmoothBasis) {β C : ℝ}
    (hb : 0 < β) {ν : ProbabilityMeasure Chart}
    (hh : ∀ᵐ z ∂ν.toMeasure, LocalHarmonic z.1)
    (hd : ∀ᵐ z ∂ν.toMeasure, NoAtoms z.2.toMeasure)
    {J : H0 → Perimeter} (hJ : Measurable J)
    (he : OneCharge t B (boundaryCharge β) β C ν J) :
    (leftLaw t (boundaryCharge β) hJ).map (unchart t β) =
      records t C (2 + 4/β^2) (representative t (weyl_meas t) β ν) := by
  rw [subcritical_product t hb hd hJ
    (ordinary_harmonic t B (charge_positive hb) hb hh hJ he),recover_records t hb]
end DiskDet.TripleAction

end
end

/-! ## HaarDiskCriterion -/
section
/-! # Arbitrary normalization of the Haar measure in Theorem 1.7

Necessity uses no assumptions on boundary chaos or on a candidate
disk law. For sufficiency the joint embedding identity remains an
explicit input. Rescaling Haar rescales the surface law reciprocally.
-/
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction
open MobiusChart CriticalLocalization PerimeterDraw Sobolev UniformEmbedding
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
attribute [local instance] perimeter_countable perimeter_pseudo
open ModeChange NearCritical SequenceLaw TwoCharge
attribute [local instance] ModeChange.TranslationTail.boundarySecondCountable
  ModeChange.TranslationTail.boundaryBorel

set_option maxHeartbeats 220000

def DiskHaar (t : Triple) (M : Measure Triple) : Prop :=
  letI := groupAt t
  M.IsHaarMeasure

theorem haar_multiple (t : Triple) {M : Measure Triple} (hm : DiskHaar t M) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ M = c • imageHaar t := by
  letI := groupAt t
  letI := topological t
  letI := localCompact
  letI : M.IsHaarMeasure := hm
  letI : (imageHaar t).IsHaarMeasure := by unfold imageHaar; infer_instance
  let k := Measure.haarScalarFactor M (imageHaar t)
  have hk : 0 < k := Measure.haarScalarFactor_pos_of_isHaarMeasure _ _
  refine ⟨k,ENNReal.coe_ne_zero.mpr hk.ne',ENNReal.coe_ne_top,?_⟩
  have he : M = k • imageHaar t := Measure.isMulLeftInvariant_eq_smul M _
  refine he.trans ?_
  ext s
  exact Measure.nnreal_smul_coe_apply _ _ _

theorem uniform_scale (t : Triple) (L : Measure LocalDual) (δ : Measure (Surface t))
    (c : ℝ≥0∞) (hc : c ≠ ∞) :
    Uniform L (c • imageHaar t) (change t) δ (chartOf t) ↔ uniformDisk t L (c • δ) := by
  have h (f : LocalDual → ℝ≥0∞) (hf : Measurable f) :
      Measurable (fun d => orbit (c • imageHaar t) (change t) f (chartOf t d)) := by
    simp only [orbit,lintegral_smul_measure,smul_eq_mul]
    exact measurable_const.mul (surface_meas t hf)
  have e (f : LocalDual → ℝ≥0∞) :
      (∫⁻ d, orbit (c • imageHaar t) (change t) f (chartOf t d) ∂δ) =
        ∫⁻ d, orbit (imageHaar t) (change t) f (chartOf t d) ∂c • δ := by
    simp only [orbit,lintegral_smul_measure,smul_eq_mul,lintegral_const_mul' c _ hc]
  exact ⟨fun u f hf => ⟨surface_meas t hf,(u f hf).2.trans (e f)⟩,
    fun u f hf => ⟨h f hf,(u f hf).2.trans (e f).symm⟩⟩

theorem any_haar_mark (t : Triple) {M : Measure Triple} (hm : DiskHaar t M)
    {L : Measure LocalDual} [SigmaFinite L] {δ : Measure (Surface t)}
    (h : Uniform L M (change t) δ (chartOf t)) :
    Marked L (change t) (inverseEdge t) := by
  obtain ⟨c,_,hc,rfl⟩ := haar_multiple t hm
  exact mark_disk t ((uniform_scale t L δ c hc).mp h)

theorem any_haar_threshold (t : Triple) {M : Measure Triple} (hm : DiskHaar t M)
    (B : SmoothBasis) {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    (h : Embedded (localLaw B p b) M (change t) (chartOf t)) :
    Marked (localLaw B p b) (change t) (inverseEdge t) ∧ 2 ≤ b := by
  letI := local_sigma B hp hb
  obtain ⟨_,_,hu⟩ := h
  have he := any_haar_mark t hm hu
  exact ⟨he,boundary_threshold t B hp hb he⟩

theorem any_haar_mixture (t : Triple) {M : Measure Triple} (hm : DiskHaar t M)
    (B A : SmoothBasis) {p β C : ℝ} (hp : 0 < p) (hb : 0 < β)
    {ν : ProbabilityMeasure Chart} {J : H0 → Perimeter} (h : JointFormula t β C ν J) :
    let L := localLaw B p (boundaryCharge β)
    let μ := (perimeterLaw C (2 + 4/β^2)).bind (surfaceLaw t A p β ν)
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ M = c • imageHaar t ∧
      SigmaFinite (c⁻¹ • μ) ∧ Uniform L M (change t) (c⁻¹ • μ) (chartOf t) ∧
      ∀ δ, Uniform L M (change t) δ (chartOf t) → δ = c⁻¹ • μ := by
  have hn : NeZero M := by
    letI := groupAt t
    letI : M.IsHaarMeasure := hm
    infer_instance
  obtain ⟨c,hc,hf,rfl⟩ := haar_multiple t hm
  letI := local_sigma B hp (charge_positive hb)
  let L := localLaw B p (boundaryCharge β)
  let μ := (perimeterLaw C (2 + 4/β^2)).bind (surfaceLaw t A p β ν)
  have hu : uniformDisk t L μ := perimeter_mixture t B A hp hb h
  have hv := (uniform_scale t L (c⁻¹ • μ) c hf).mpr
    (by rw [smul_smul,ENNReal.mul_inv_cancel hc hf,one_smul]; exact hu)
  refine ⟨c,hc,hf,rfl,uniform_sigmaFinite (change_meas t) hv (forget t)
    (forget_meas t) (forget_chart_change t),hv,?_⟩
  intro δ hδ
  have he := disk_unique t ((uniform_scale t L δ c hf).mp hδ) hu
  change δ = c⁻¹ • μ
  rw [← he,smul_smul,ENNReal.inv_mul_cancel hc hf,one_smul]

/-- For a fixed Haar measure, the sharp obstruction and the implication
from uniform embedding to an invariant mark are unconditional. -/
theorem necessary_implications (t : Triple) {M : Measure Triple} (hm : DiskHaar t M)
    (B : SmoothBasis) {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    let L := localLaw B p b
    (Embedded L M (change t) (chartOf t) → Marked L (change t) (inverseEdge t)) ∧
    (Marked L (change t) (inverseEdge t) → 2 ≤ b) :=
  ⟨fun h => (any_haar_threshold t hm B hp hb h).1,boundary_threshold t B hp hb⟩
end DiskDet.TripleAction

end
end

/-! ## PalmSubcritical -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass RadialMeasure HarmonicKernel MobiusChart
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance bCountPalmSubcritical : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSubcritical : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSubcritical : Nonempty B := ⟨unitMark⟩
local instance probPalmSubcritical : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev PerimeterDraw ModeChange CriticalLocalization
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel

open NearCritical
/-! The strict subcritical branch of the uniform embedding criterion.
This constructs an actual measure on the quotient using the radial chart. -/
variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

theorem radial_one_charge (A : SmoothBasis) {p : ℝ} (hp : 0 < p) :
    OneCharge target A p a (diskConstant ha hb) (radialChart ha hb) (radialJ ha hb) :=
  radial_joint_full ha hb A A p hp

def radialDisks (A : SmoothBasis) (p : ℝ) :=
  (perimeterLaw (diskConstant ha hb) (2 + 4/a^2)).bind (surfaceLaw target A p a (radialChart ha hb))

theorem radial_unique (A A' : SmoothBasis) {p : ℝ} (hp : 0 < p) :
    SigmaFinite (radialDisks ha hb A' p) ∧
      uniformDisk target (localLaw A p (boundaryCharge a)) (radialDisks ha hb A' p) ∧
      ∀ δ, uniformDisk target (localLaw A p (boundaryCharge a)) δ →
        δ = radialDisks ha hb A' p :=
  unique_mixture target A A' hp ha (radial_joint_full ha hb)

theorem radial_arbitrary_haar {M : Measure Triple} (hm : DiskHaar target M)
    (A A' : SmoothBasis) {p : ℝ} (hp : 0 < p) :
    let L := localLaw A p (boundaryCharge a)
    let μ := radialDisks ha hb A' p
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ M = c • imageHaar target ∧
      SigmaFinite (c⁻¹ • μ) ∧ Uniform L M (change target) (c⁻¹ • μ) (chartOf target) ∧
      ∀ δ, Uniform L M (change target) δ (chartOf target) → δ = c⁻¹ • μ :=
  any_haar_mixture target hm A A' hp ha (radial_joint_full ha hb)

theorem strict_embedding {M : Measure Triple} (hm : DiskHaar target M)
    (A : SmoothBasis) {p b : ℝ} (hp : 0 < p) (hb : 2 < b) :
    Embedded (localLaw A p b) M (change target) (chartOf target) := by
  obtain ⟨a,⟨⟨ha,h₂⟩,he⟩,_⟩ := (beta_iff b).mpr hb.le
  have hlt : a < 2 := h₂.lt_of_ne (by
    intro h
    rw [← he,h] at hb
    norm_num [boundaryCharge] at hb)
  rw [← he]
  obtain ⟨c,_,_,_,hs,hu,_⟩ := radial_arbitrary_haar ha hlt hm A A hp
  exact ⟨_,hs,hu⟩

theorem noncritical_criterion {M : Measure Triple} (hm : DiskHaar target M)
    (A : SmoothBasis) {p b : ℝ} (hp : 0 < p) (hb : 0 < b) (hn : b ≠ 2) :
    let L := localLaw A p b
    (2 ≤ b ↔ Embedded L M (change target) (chartOf target)) ∧
    (Embedded L M (change target) (chartOf target) ↔
      Marked L (change target) (inverseEdge target)) := by
  obtain ⟨h₁,h₂⟩ := necessary_implications target hm A hp hb
  have h₃ := fun h : 2 ≤ b => strict_embedding hm A hp (h.lt_of_ne hn.symm)
  exact ⟨⟨h₃,h₂ ∘ h₁⟩,⟨h₁,h₃ ∘ h₂⟩⟩

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmResampling -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass RadialMeasure HarmonicKernel MobiusChart
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance bCountPalmResampling : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmResampling : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmResampling : Nonempty B := ⟨unitMark⟩
local instance probPalmResampling : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev PerimeterDraw ModeChange CriticalLocalization
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel

open NearCritical
/-! Sampling three fresh marks and returning to the three-point chart
preserves the full joint harmonic and length law. -/
variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

theorem chart_harmonic :
    ∀ᵐ z ∂(radialChart ha hb).toMeasure, LocalHarmonic z.1 := by
  apply (ae_map_iff (unitChart_meas ha hb).aemeasurable
    (isClosed_localHarmonic.preimage continuous_fst).measurableSet).mpr
  rw [sub_tilt_equivalent ha hb]
  filter_upwards [regularSample_ae] with x hx
  have h₁ := (localHarmonic_code _).mpr (hx.2.1.weakHarmonic hx.2.2.1)
  have h₂ := (localHarmonic_code _).mpr weakHarmonic_one
  have hr : Represents DiskInsertions.logField (fun z => -Real.log ‖1 - z^3‖) :=
    represents_observe DiskInsertions.logPlane_ae
  have h₃ := (localHarmonic_code _).mpr (hr.weakHarmonic form_insert.harmonic)
  intro t
  simp only [unitChart,insertion,map_add,map_smul,h₁ t,h₂ t,h₃ t,smul_zero,add_zero]

theorem diffuse_meas : MeasurableSet {z : Chart | NoAtoms z.2.toMeasure} := by
  let T := {p : BoundaryPoint × BoundaryPoint | p.1 = p.2}
  have ht : MeasurableSet T := (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hm : Measurable (fun z : Chart => z.2.toMeasure.prod z.2.toMeasure) :=
    ProbabilityMeasure.measurable_fun_prod.comp (measurable_snd.prodMk measurable_snd)
  convert ((Measure.measurable_coe ht).comp hm) (measurableSet_singleton 0) using 1
  ext z
  simp only [mem_setOf_eq,ChartLimit.noAtoms_iff_two_marks,ae_iff,not_not,mem_preimage,
    Function.comp_apply,mem_singleton_iff,T]

theorem chart_diffuse :
    ∀ᵐ z ∂(radialChart ha hb).toMeasure, NoAtoms z.2.toMeasure := by
  apply (ae_map_iff (unitChart_meas ha hb).aemeasurable diffuse_meas).mpr
  filter_upwards [sub_unit_diffuse ha hb] with x hx
  change NoAtoms ((sub_unit ha hb x).toMeasure.map rim.symm)
  constructor
  intro v
  rw [Measure.map_apply rim.symm.continuous.measurable (measurableSet_singleton v),
    show rim.symm ⁻¹' {v} = {rim v} by
      ext z
      exact rim.toEquiv.symm_apply_eq]
  exact hx.measure_singleton _

theorem chart_resampling :
    representative target (weyl_meas target) a (radialChart ha hb) = radialChart ha hb := by
  obtain ⟨A⟩ := has_smooth_basis
  have he := ordinary_harmonic target A (charge_pos ha) ha (chart_harmonic ha hb)
    (radialJ_meas ha hb) (radial_one_charge ha hb A (charge_pos ha))
  have hm := subcritical_product target ha (chart_diffuse ha hb) (radialJ_meas ha hb) he
  have hr := radial_leftLaw ha hb
  rw [power,perimeter_exponent ha (show boundaryCharge a = 2/a + a/2 from rfl)] at hr
  exact (chart_unique target ha (diskConstant_pos ha hb) (diskConstant_pos ha hb)
    (hm.symm.trans hr)).2

theorem fresh_marks {L : ℝ} (hL : 0 < L) :
    selected target (weyl_meas target) (disksAt a (radialChart ha hb)) L =
    atLength a L (radialChart ha hb) := by
  rw [selected_all target (weyl_meas target) (weyl_constants target) ha _ L hL,
    chart_resampling ha hb]

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmUnitDisk -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass RadialMeasure HarmonicKernel MobiusChart
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance bCountPalmUnitDisk : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmUnitDisk : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmUnitDisk : Nonempty B := ⟨unitMark⟩
local instance probPalmUnitDisk : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev PerimeterDraw ModeChange CriticalLocalization
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel

open NearCritical
/-! The same unit chart before localization, in the global H⁻¹ space. -/
variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

def rawUnit (x : Ω) : DiskPair :=
  (harmonicDistribution x + shift a (markedMass ha hb x) 1 • oneImage +
    a • DiskInsertions.logField,asPerimeter (asRim (sub_unit ha hb x)))

theorem rawUnit_meas : Measurable (rawUnit ha hb) := by
  have hs : Measurable (fun x => shift a (markedMass ha hb x) 1) :=
    measurable_const.mul (measurable_const.div (marked_meas ha hb)).log
  exact ((measurable_harmonicDistribution.add (hs.smul measurable_const)).add
    measurable_const).prodMk
      ((show Continuous asPerimeter from ProbabilityMeasure.toFiniteMeasure_continuous).measurable.comp
        (rim_meas.comp (sub_unit_meas ha hb)))

def unitEnsemble : Ensemble :=
  ⟨(sub_tilt ha hb).map (rawUnit ha hb), by
    haveI := sub_tilt_probability ha hb
    exact Measure.isProbabilityMeasure_map (rawUnit_meas ha hb).aemeasurable⟩

theorem unit_code (x : Ω) :
    localCode (rawUnit ha hb x).1 = (unitChart ha hb x).1 := by
  simp only [rawUnit,unitChart,insertion,map_add,map_smul]

theorem unit_harmonic :
    ∀ᵐ z ∂(unitEnsemble ha hb).toMeasure, WeakHarmonic z.1 := by
  apply (ae_map_iff (rawUnit_meas ha hb).aemeasurable
    (isClosed_weakHarmonic.preimage continuous_fst).measurableSet).mpr
  have h : ∀ᵐ x ∂sub_tilt ha hb, LocalHarmonic (unitChart ha hb x).1 :=
    ae_of_ae_map (unitChart_meas ha hb).aemeasurable (chart_harmonic ha hb)
  filter_upwards [h] with x hx
  exact (localHarmonic_code _).mp (by rw [unit_code]; exact hx)

def localPair (z : DiskPair) : Pair := (localCode z.1,z.2)

theorem localPair_meas : Measurable localPair :=
  (measurable_localCode.comp measurable_fst).prodMk measurable_snd

theorem scaled_local {L : ℝ} (hl : 0 < L) :
    (scaled (unitEnsemble ha hb) a L.toNNReal).toMeasure.map localPair =
    (atLength a L (radialChart ha hb)).toMeasure := by
  rw [scaled,ProbabilityMeasure.toMeasure_map,atLength_eval,
    Measure.map_map localPair_meas (background_continuous _ _).measurable]
  change ((sub_tilt ha hb).map (rawUnit ha hb)).map _ =
    ((sub_tilt ha hb).map (unitChart ha hb)).map _
  rw [Measure.map_map (localPair_meas.comp (background_continuous _ _).measurable)
      (rawUnit_meas ha hb),Measure.map_map (put_meas a L) (unitChart_meas ha hb)]
  congr 1
  funext x
  apply Prod.ext
  · simp only [Function.comp_apply,localPair,background,map_smul,map_add,
      Real.coe_toNNReal _ hl.le,unit_code,putLength,coefficients]
  · rfl

theorem qDisk_local (A : SmoothBasis) (p : ℝ) {L : ℝ} (hl : 0 < L) :
    (qDisk A (unitEnsemble ha hb) p a L.toNNReal).toMeasure.map localPair =
    fullAt A p a L (radialChart ha hb) := by
  let σ := (scaled (unitEnsemble ha hb) a L.toNNReal).toMeasure
  let G := (gaussianLaw A.e).toMeasure
  have he : (σ.map localPair).prod G = (σ.prod G).map (Prod.map localPair id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map σ G localPair_meas measurable_id
  rw [qDisk,jointLaw,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,
    Measure.map_map localPair_meas (continuous_addGaussian _).measurable,
    fullAt,← scaled_local ha hb hl,he,Measure.map_map (addBulk_meas p)
      (localPair_meas.prodMap measurable_id)]
  congr 1
  funext z
  simp only [Function.comp_apply,localPair,addGaussian,addBulk,map_add,map_smul]
  rfl

theorem fixed_bulk_energy (A : SmoothBasis) (L : ℝ≥0) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    let P := fun n => pairLaw A (scaled (unitEnsemble ha hb) a L) n p q
    (∀ n, (P n).toMeasure = (qDisk A (unitEnsemble ha hb) p a L).toMeasure.withDensity
      (perimeterWeight A energyDet n p q)) ∧
    (∀ n, (P n).toMeasure.map Prod.snd =
      (unitEnsemble ha hb).toMeasure.map (dilate L ∘ Prod.snd)) ∧
    Tendsto P atTop (𝓝 (qDisk A (unitEnsemble ha hb) q a L)) :=
  fixed_perimeter A energyDet_formula (unit_harmonic ha hb) a L hp hq

end DiskDet.TripleAction.Palm

end
end

/-! ## MarkedRadialTranslation -/
section
/-!
# Translations of the perimeter-biased three-mark radial measure

This file uses the actual shifted Gaussian sequence and the radial limit
for a² < 2. The exponential covariance of this limit follows from the
polynomial shift at every radius and a common almost sure subsequence.
The identification with semicircle boundary chaos and the disk law
is a separate input to any application to the full paper.
-/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace DiskDet.MarkedRadial
open ModeChange ModeChange.TranslationTail ModeChange.Subcritical HarmonicMass
open RadialMeasure RadialPairMoment
local notation "Pstd" => Loops.coordinateLaw 1
local notation "B" => UniformEmbedding.Boundary
local notation "Ω" => (ℕ → ℝ)
local notation "I" => Set.Ico (0 : ℝ) 1
set_option maxHeartbeats 600000
variable {a q r : ℝ} {ζ : ℂ}

local instance : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1

local instance : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

def center (q a : ℝ) (x : Ω) : Ω := fun j => q * (x j - Subcritical.mean q a j)

theorem center_meas (q a : ℝ) : Measurable (center q a) := by unfold center; fun_prop

theorem left_inverse (hq : 0 < q) (a : ℝ) (x : Ω) : center q a (affine q a x) = x := by
  funext i
  simp [center, affine, hq.ne']

theorem center_law (hq : 0 < q) (a : ℝ) : (Subcritical.base q a).map (center q a) = Pstd := by
  rw [← standard_to_base,Measure.map_map (center_meas _ _) (measurable_affine _ _),
    show center q a ∘ affine q a = id from funext (left_inverse hq a),Measure.map_id]

theorem center_ae (hq : 0 < q) {p : Ω → Prop} (h : ∀ᵐ x ∂Pstd, p x) :
    ∀ᵐ x ∂Subcritical.base q a, p (center q a x) := by
  rw [← center_law hq a] at h
  exact ae_of_ae_map (center_meas _ _).aemeasurable h

theorem shift_field (q a : ℝ) (n : ℕ) (u x : Ω)
    (hx : center q a x ∉ exceptional) (hy : center q a (shift n u x) ∉ exceptional)
    (hr : r ∈ I) (z : B) :
    radial r (center q a (shift n u x)) z =
      radial r (center q a x) z + q * poly n u (r * z.val) := by
  let w := (r : ℂ) * z.val
  have hh (y : Ω) (h : center q a y ∉ exceptional) :
      Tendsto (fun N => ∑ j ∈ Finset.range N, center q a y j * mode j w) atTop
        (𝓝 (radial r (center q a y) z)) := by
    have hw : Summable (fun j => center q a y j ^ 2 * ‖planeMode j‖ ^ 2) :=
      by_contra fun he => h (subset_toMeasurable _ _ he)
    rw [radial_eq h hr]
    exact ((field_locally hw).hasSum (mem_ball_zero_iff.mpr
      ((radial_norm hr.1 z).trans_lt hr.2))).tendsto_sum_nat
  apply tendsto_nhds_unique (hh _ hy)
  refine ((hh _ hx).add_const (q * poly n u w)).congr' ?_
  filter_upwards [eventually_ge_atTop (2*n)] with N hN
  have hs : (∑ j ∈ Finset.range N, if j < 2*n then q * (u j * mode j w) else 0) =
      q * poly n u w := by
    rw [← Finset.sum_subset (s₁ := Finset.range (2*n)) (Finset.range_mono hN)
      (by intro j _ hj; simp [Finset.mem_range.mpr.mt hj])]
    unfold poly HarmonicEnergy.polynomial
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => if_pos (Finset.mem_range.mp hj)
  rw [← hs,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold center shift
  split <;> ring

def multiplier (q a : ℝ) (n : ℕ) (u : Ω) : C(ℝ × B, ℝ≥0) :=
  ⟨fun p => ⟨Real.exp (speed q a * poly n u (p.1 * p.2.val)), (Real.exp_pos _).le⟩, by
    have := continuous_poly n u
    fun_prop⟩

def mulTest (q a : ℝ) (n : ℕ) (u : Ω) (r : ℝ) : B →ᵇ ℝ≥0 :=
  .mkOfCompact ((multiplier q a n u).curry r)

theorem mulTest_tendsto (q a : ℝ) (n : ℕ) (u : Ω) {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 1)) :
    Tendsto (fun i => mulTest q a n u (v i)) atTop (𝓝 (mulTest q a n u 1)) :=
  BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
    (ContinuousMap.tendsto_iff_tendstoUniformly.mp
      (((multiplier q a n u).curry.continuous.tendsto 1).comp hv))

theorem W_shift (n : ℕ) (u x : Ω)
    (hx : center q a x ∉ exceptional) (hy : center q a (shift n u x) ∉ exceptional)
    (hr : r ∈ I) (z : B) :
    W a r (center q a (shift n u x)) z =
      W a r (center q a x) z * (mulTest q a n u r z : ℝ) := by
  change _ = _ * Real.exp (speed q a * poly n u (r * z.val))
  unfold W UniformEmbedding.weight speed
  rw [shift_field _ _ _ _ _ hx hy hr,← Real.exp_add]
  congr 1
  ring

theorem tilted_test (n : ℕ) (u x : Ω)
    (hx : center q a x ∉ exceptional) (hy : center q a (shift n u x) ∉ exceptional)
    (hr : r ∈ I) (f : B →ᵇ ℝ≥0) :
    (cutoff a r hr (center q a (shift n u x))).testAgainstNN f =
      (cutoff a r hr (center q a x)).testAgainstNN (mulTest q a n u r * f) := by
  apply ENNReal.coe_injective
  rw [FiniteMeasure.testAgainstNN_coe_eq,FiniteMeasure.testAgainstNN_coe_eq]
  have hc (y : Ω) : (cutoff a r hr y : Measure B) =
      mCircle.withDensity (fun z => ENNReal.ofReal (W a r y z)) := rfl
  simp_rw [hc]
  rw [lintegral_withDensity_eq_lintegral_mul _
      (W_continuous a hr _).measurable.ennreal_ofReal f.continuous.measurable.coe_nnreal_ennreal,
    lintegral_withDensity_eq_lintegral_mul _ (W_continuous a hr _).measurable.ennreal_ofReal
      (mulTest q a n u r * f).continuous.measurable.coe_nnreal_ennreal]
  apply lintegral_congr
  intro z
  rw [Pi.mul_apply, Pi.mul_apply,W_shift n u x hx hy hr,ENNReal.ofReal_mul (W_pos _ _ _ _).le,
    ENNReal.ofReal_coe_nnreal,BoundedContinuousFunction.mul_apply,ENNReal.coe_mul,mul_assoc]

theorem test_limit (ha : a^2 < 2) (hq : 0 < q) (hζ : IsPrimitiveRoot ζ 3)
    (n : ℕ) (u : Ω) :
    ∀ᵐ x ∂Subcritical.base q a, ∀ f : B →ᵇ ℝ≥0,
      (limit ha (center q a (shift n u x))).testAgainstNN f =
        (limit ha (center q a x)).testAgainstNN (mulTest q a n u 1 * f) := by
  obtain ⟨v,hv,hl⟩ := radii_exist
  obtain ⟨s,hs,h⟩ := converges ha v hv hl id strictMono_id
  have hh := center_ae (a := a) hq (regular_ae.and h)
  have hh' : ∀ᵐ x ∂(Subcritical.base q a).map (shift n u), center q a x ∉ exceptional ∧
      Tendsto (fun i => cutoff a (v (s i)) (hv (s i)) (center q a x))
        atTop (𝓝 (limit ha (center q a x))) := by
    rw [gaussian_translation hq hζ]
    exact (withDensity_absolutelyContinuous _ _).ae_le hh
  filter_upwards [hh,ae_of_ae_map (measurable_shift n u).aemeasurable hh'] with x hx hy f
  have h₁ := FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mp hy.2 f
  have hmul : Tendsto (fun i => mulTest q a n u (v (s i)) * f) atTop
      (𝓝 (mulTest q a n u 1 * f)) := by
    apply BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
    have hF := ((multiplier q a n u).curry.continuous.tendsto 1).comp (hl.comp hs.tendsto_atTop)
    exact ContinuousMap.tendsto_iff_tendstoUniformly.mp
      (hF.mul (tendsto_const_nhds (x := f.toContinuousMap)))
  have h₂ := CriticalLength.varying_test hx.2 hmul
  exact tendsto_nhds_unique h₁ (h₂.congr' (Eventually.of_forall fun i =>
    (tilted_test n u x hx.1 hy.1 (hv (s i)) f).symm))

def jac (q a : ℝ) (n : ℕ) (u : Ω) (z : B) :=
  ENNReal.ofReal (Real.exp (speed q a * poly n u z.val))

theorem jac_eq (q a : ℝ) (n : ℕ) (u : Ω) (z : B) :
    jac q a n u z = (mulTest q a n u 1 z : ℝ≥0∞) := by
  rw [← ENNReal.ofReal_coe_nnreal]
  change _ = ENNReal.ofReal (Real.exp (speed q a * poly n u ((1 : ℝ) * z.val)))
  simp [jac]

theorem covariance (ha : a^2 < 2) (hq : 0 < q) (hζ : IsPrimitiveRoot ζ 3) (n : ℕ) (u : Ω) :
    ∀ᵐ x ∂Subcritical.base q a, inserted ha (center q a (shift n u x)) =
      (inserted ha (center q a x)).withDensity (jac q a n u) := by
  filter_upwards [test_limit ha hq hζ n u] with x hx
  have hm : Measurable (jac q a n u) := by
    simp_rw [show jac q a n u = fun z => (mulTest q a n u 1 z : ℝ≥0∞) from funext (jac_eq _ _ _ _)]
    exact (mulTest q a n u 1).continuous.measurable.coe_nnreal_ennreal
  let μ : Measure B := limit ha (center q a x)
  have he : (limit ha (center q a (shift n u x)) : Measure B) =
      μ.withDensity (jac q a n u) := by
    haveI : IsFiniteMeasure (μ.withDensity (jac q a n u)) := by
      constructor
      rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
      simp_rw [jac_eq]
      exact (mulTest q a n u 1).lintegral_lt_top_of_nnreal μ
    apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
    intro f
    rw [← FiniteMeasure.testAgainstNN_coe_eq,hx,FiniteMeasure.testAgainstNN_coe_eq,
      lintegral_withDensity_eq_lintegral_mul _ hm f.continuous.measurable.coe_nnreal_ennreal]
    apply lintegral_congr
    intro z
    rw [BoundedContinuousFunction.mul_apply,ENNReal.coe_mul,Pi.mul_apply,jac_eq]
  unfold inserted
  rw [he,← withDensity_mul _ hm (measurable_insertion a).ennreal_ofReal,
    ← withDensity_mul _ (measurable_insertion a).ennreal_ofReal hm]
  rw [mul_comm (jac q a n u)]

def toSphere (z : B) : TranslationTail.Boundary := ⟨z.val, by simp [z.property]⟩

theorem sphere_meas : Measurable toSphere :=
  measurable_subtype_coe.subtype_mk

def rawKernel (q : ℝ) (ha : a^2 < 2) : Kernel Ω TranslationTail.Boundary :=
  ⟨fun x => (inserted ha (center q a x)).map toSphere, by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp_rw [Measure.map_apply sphere_meas hs]
    exact (Measure.measurable_coe (sphere_meas hs)).comp
      ((inserted_measurable ha).comp (center_meas q a))⟩

theorem kernel_total (q : ℝ) (ha : a^2 < 2) (x : Ω) :
    rawKernel q ha x Set.univ = inserted ha (center q a x) Set.univ := by
  change ((inserted ha (center q a x)).map toSphere) Set.univ = _
  rw [Measure.map_apply sphere_meas MeasurableSet.univ,Set.preimage_univ]

theorem kernel_good (hq : 0 < q) (ha : a^2 < 2) :
    ∀ᵐ x ∂Subcritical.base q a, x ∈ KernelLength.good (rawKernel q ha) := by
  filter_upwards [center_ae (a := a) hq (finite_positive ha)] with x hx
  change rawKernel q ha x Set.univ ≠ 0 ∧ rawKernel q ha x Set.univ ≠ ⊤
  rw [kernel_total]
  exact ⟨hx.1.ne',hx.2.1.ne⟩

theorem kernel_moment (hq : 0 < q) (ha : a^2 < 2) (ha₀ : 0 < a) :
    Integrable (fun x => (rawKernel q ha x Set.univ).toReal ^ (4/a^2-2))
      (Subcritical.base q a) := by
  have hi := (perimeter_moment ha (sq_pos_of_pos ha₀)).1
  rw [← center_law hq a] at hi
  simp_rw [kernel_total]
  exact hi.comp_measurable (center_meas q a)

/-- The probability and finite polynomial translation formula for the radial
three-mark measure with the paper's exponent and shifted coordinates. -/
theorem radial_translation (hq : 0 < q) (ha : a^2 < 2) (ha₀ : 0 < a)
    (hζ : IsPrimitiveRoot ζ 3) :
    let P := (KernelLength.data (rawKernel q ha)).law q a (4/a^2-2)
    IsProbabilityMeasure P ∧ Formula P ζ q (speed q a) (4/a^2-2) := by
  apply KernelLength.subcritical_translation _ hq hζ (kernel_good hq ha) _ (kernel_moment hq ha ha₀)
  intro n u
  filter_upwards [covariance ha hq hζ n u] with x hx
  change (inserted ha (center q a (shift n u x))).map toSphere =
    ((inserted ha (center q a x)).map toSphere).withDensity _
  have hm : Measurable (fun z : TranslationTail.Boundary =>
      ENNReal.ofReal (Real.exp (speed q a * poly n u z.val))) := by
    have := continuous_poly n u
    fun_prop
  rw [hx,SequenceLaw.map_density_comp _ sphere_meas hm]
  rfl

theorem harmonic_tail (hq : 0 < q) (ha : a^2 < 2) (ha₀ : 0 < a)
    (hζ : IsPrimitiveRoot ζ 3) (M : ℕ) :
    let P := (KernelLength.data (rawKernel q ha)).law q a (4/a^2-2)
    let H := fun w => ∑' j, coeff j w • planeMode j
    (∀ᵐ w ∂P, HasSum (fun j => coeff j w • planeMode j) (H w)) ∧
    Integrable (fun w => ‖H w - ∑ j ∈ Finset.range (2*M), coeff j w • planeMode j‖ ^ 2) P ∧
    ∀ᵐ w ∂P,
      P[fun v => ‖H v - ∑ j ∈ Finset.range (2*M), coeff j v • planeMode j‖ ^ 2 |
          MeasurableSpace.comap (projection coeff M) inferInstance] w ≤
        4 * Real.pi * Real.exp (momentCost q (speed q a) (4/a^2-2)) / (M + 1) := by
  obtain ⟨hP,hF⟩ := radial_translation hq ha ha₀ hζ
  exact hF.conditional_tail (hζ.norm'_eq_one (by decide)) hq (by unfold speed; positivity) M

def sampleState (q : ℝ) (ha : a^2 < 2) : Ω → TranslationTail.State :=
  (KernelLength.data (rawKernel q ha)).state ∘ affine q a

theorem sampleState_meas (q : ℝ) (ha : a^2 < 2) : Measurable (sampleState q ha) :=
  (KernelLength.data (rawKernel q ha)).measurable_state.comp (measurable_affine q a)

theorem fixed_sample (hq : 0 < q) (ha : a^2 < 2) :
    ∀ᵐ x ∂Pstd, KernelLength.fixed (rawKernel q ha) (affine q a x) =
      (inserted ha x).map toSphere := by
  have h := kernel_good hq ha
  rw [← standard_to_base] at h
  filter_upwards [ae_of_ae_map (measurable_affine _ _).aemeasurable h] with x hx
  rw [KernelLength.fixed,if_pos hx]
  change (inserted ha (center q a (affine q a x))).map toSphere = _
  rw [left_inverse hq]

theorem mass_sample (hq : 0 < q) (ha : a^2 < 2) :
    ∀ᵐ x ∂Pstd, (KernelLength.data (rawKernel q ha)).mass (affine q a x) =
      RadialMeasure.perimeter ha x := by
  filter_upwards [fixed_sample hq ha] with x hx
  change (KernelLength.fixed (rawKernel q ha) (affine q a x) Set.univ).toReal = _
  rw [hx,Measure.map_apply sphere_meas MeasurableSet.univ,Set.preimage_univ]
  rfl

theorem sample_length (hq : 0 < q) (ha : a^2 < 2) :
    ∀ᵐ x ∂tilted ha, (sampleState q ha x).1 = affine q a x ∧
      TranslationTail.length (sampleState q ha x) =
        (DiskDet.Boundary.unitPerimeter (inserted ha x)).map toSphere := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [fixed_sample hq ha] with x hx
  refine ⟨rfl,?_⟩
  change (KernelLength.fixed (rawKernel q ha) (affine q a x) Set.univ)⁻¹ •
    KernelLength.fixed (rawKernel q ha) (affine q a x) = _
  rw [hx,Measure.map_apply sphere_meas MeasurableSet.univ,Set.preimage_univ]
  ext s hs
  rw [Measure.smul_apply,Measure.map_apply sphere_meas hs,Measure.map_apply sphere_meas hs,
    DiskDet.Boundary.unitPerimeter,Measure.smul_apply]

theorem law_eq (hq : 0 < q) (ha : a^2 < 2) (ha₀ : 0 < a) :
    (KernelLength.data (rawKernel q ha)).law q a (4/a^2-2) =
      (tilted ha).map (sampleState q ha) := by
  let d := KernelLength.data (rawKernel q ha)
  have hz : d.partition q a (4/a^2-2) =
      ∫⁻ x, (((RadialMeasure.perimeter ha x).toNNReal ^ (4/a^2-2) : ℝ≥0) : ℝ≥0∞) ∂Pstd := by
    rw [partition_from_standard,normalizer ha (sq_pos_of_pos ha₀),
      ofReal_integral_eq_lintegral_ofReal (perimeter_moment ha (sq_pos_of_pos ha₀)).1
        (ae_of_all _ fun x => Real.rpow_nonneg
          (show 0 ≤ RadialMeasure.perimeter ha x from ENNReal.toReal_nonneg) _)]
    apply lintegral_congr_ae
    filter_upwards [mass_sample hq ha] with x hx
    unfold d
    rw [hx]
  rw [law_from_standard]
  have hw : (d.bias (4/a^2-2) (d.partition q a (4/a^2-2)) ∘ affine q a) =ᵐ[Pstd]
      RadialMeasure.bias ha := by
    filter_upwards [mass_sample hq ha] with x hx
    rw [Function.comp_apply,Raw.bias,hz,RadialMeasure.bias,DiskDet.Boundary.perimeterBias,
      DiskDet.Boundary.normalize]
    simp only [div_eq_mul_inv]
    change d.mass (affine q a x) = _ at hx
    rw [hx,ENNReal.ofReal,Real.toNNReal_rpow_of_nonneg
      (show 0 ≤ RadialMeasure.perimeter ha x from ENNReal.toReal_nonneg)]
  exact congrArg (fun μ : Measure Ω => μ.map (sampleState q ha)) (withDensity_congr_ae hw)

/-- C.1 for the explicit radial pair at the prescribed boundary charge. -/
theorem sampled_translation (ha₀ : 0 < a) (ha : a^2 < 2) (hζ : IsPrimitiveRoot ζ 3) :
    let q := boundaryCharge a
    let P := (tilted ha).map (sampleState q ha)
    IsProbabilityMeasure P ∧ Formula P ζ q (speed q a) (4/a^2-2) := by
  have hq : 0 < boundaryCharge a := by linarith [charge_lower ha₀]
  have ht := radial_translation hq ha ha₀ hζ
  dsimp only at ht
  rw [law_eq hq ha ha₀] at ht
  exact ht

open Gaussian SequenceLaw Translation

/-- The density and logarithmic modulus in C.2 at every finite degree.
This assertion concerns fixed subcritical parameters. -/
theorem sampled_projection (ha₀ : 0 < a) (ha : a^2 < 2) (hζ : IsPrimitiveRoot ζ 3)
    (M : ℕ) :
    let q := boundaryCharge a
    let P := (tilted ha).map (sampleState q ha)
    let s := speed q a
    let r := 4/a^2-2
    let Z := expectedPower (K := 2*M) P s r
    (∀ v, Integrable (fun w : TranslationTail.State => perimeterPower s r
      (w, v - firstModes (2*M) w.1)) P) ∧
    Measurable Z ∧ (∀ v, 0 < Z v) ∧
    P.map (fun w => firstModes (2*M) w.1) =
      (modes q (ModeChange.center q a : Vec (2*M))).withDensity (fun v => ENNReal.ofReal (Z v)) ∧
    ∀ v u, |Real.log (Z (v + u)) - Real.log (Z v)| ≤ |r| * s * boundaryNorm u := by
  have hq : 0 < boundaryCharge a := by linarith [charge_lower ha₀]
  let c : Charges := ⟨boundaryCharge a,boundaryCharge a,a,hq,hq⟩
  obtain ⟨hP,hF⟩ := sampled_translation ha₀ ha hζ
  exact Formula.mode_density (a := c) hF hζ rfl M (by unfold speed; positivity)

/-- C.3 under the same pushforward law. -/
theorem sampled_cosh (ha₀ : 0 < a) (ha : a^2 < 2) (hζ : IsPrimitiveRoot ζ 3)
    {j M n : ℕ} (hjn : j / 2 + 1 = n) (hMn : M < n) :
    let q := boundaryCharge a
    let P := (tilted ha).map (sampleState q ha)
    let ξ := fun w => pairing (projection coeff n w) (mode j)
    Integrable (fun w => Real.cosh (ξ w)) P ∧
    ∀ᵐ w ∂P, P[fun v => Real.cosh (ξ v) |
        MeasurableSpace.comap (projection coeff M) inferInstance] w ≤
      Real.exp ((1/2 + Real.sqrt 2 * speed q a * (3 + |4/a^2-2|)) / q^2) := by
  have hq : 0 < boundaryCharge a := by linarith [charge_lower ha₀]
  obtain ⟨hP,hF⟩ := sampled_translation ha₀ ha hζ
  exact hF.conditional_cosh (hζ.norm'_eq_one (by decide)) hq
    (by unfold speed; positivity) hjn hMn

end DiskDet.MarkedRadial
end

end
