import DiskDet.CriticalLocalization

/-! ## CriticalRescaling -/
section
/-!
# Rescaling both sides of the marked embedding law in Appendix B

Here the input law uses the original unscaled perimeter, with a separate
measure on triples for the inverse images of the target marks. The law of
the samples is transported before testing or cutting off the infinite law.
-/
open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace DiskDet.CriticalLocalization
open Sobolev PerimeterDraw UniformEmbedding MobiusChart SequenceLaw ModeChange ProbabilityTheory
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
attribute [local instance] perimeter_countable perimeter_pseudo

def stretch (k : ℝ≥0) (z : State) : State := ((z.1.1, dilate k z.1.2), z.2)

theorem continuous_stretch (k : ℝ≥0) : Continuous (stretch k) :=
  ((continuous_fst.comp continuous_fst).prodMk
    ((continuous_dilate k).comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd

theorem left_stretch (B : SmoothBasis) (t : Triple) {b : ℝ} (hb : 0 < b)
    {J : H0 → Perimeter} (hJ : Measurable J) {k : ℝ≥0} (hk : 0 < k) :
    (leftLaw t b hJ).map (stretch k) =
      leftLaw t b ((continuous_dilate k).measurable.comp hJ) := by
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF (continuous_stretch k).measurable,
    left_disk_integral B one_pos hb t hJ (F := fun z => F (stretch k z)) (hF.comp (continuous_stretch k).measurable),
    left_disk_integral B one_pos hb t _ hF]
  apply lintegral_congr
  intro w
  simp only [Function.comp_apply,iid_dilate_all hk]
  rfl

abbrev base (m : Measure Triple) : Measure Parameters :=
  (volume.restrict (Ioi (0:ℝ))).prod m

theorem base_positive (m : Measure Triple) [SFinite m] :
    ∀ᵐ u ∂base m, 0 < u.1 := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst)).mpr
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with x hx
  exact ae_of_all _ fun _ => hx

theorem base_nonzero (m : Measure Triple) [SFinite m] [NeZero m] :
    NeZero (base m) := by
  constructor
  intro he
  have hz : base m univ = 0 := by rw [he]; rfl
  rw [base,← univ_prod_univ,Measure.prod_prod,Measure.restrict_apply_univ,Real.volume_Ioi] at hz
  exact (mul_ne_zero ENNReal.top_ne_zero (NeZero.ne (m univ))) hz

theorem base_local (m : Measure Triple) [SFinite m] [IsLocallyFiniteMeasure m] :
    IsLocallyFiniteMeasure (base m) := by
  constructor
  intro u
  obtain ⟨s,hs,ho,hf⟩ := (volume : Measure ℝ).exists_isOpen_measure_lt_top u.1
  obtain ⟨v,hv,hp,hg⟩ := m.exists_isOpen_measure_lt_top u.2
  refine ⟨s ×ˢ v,(ho.prod hp).mem_nhds ⟨hs,hv⟩,?_⟩
  rw [base,Measure.prod_prod]
  exact ENNReal.mul_lt_top (lt_of_le_of_lt (Measure.restrict_le_self s) hf) hg

theorem base_density (m : Measure Triple) [SFinite m] {C : ℝ} (hC : 0 ≤ C) (p : ℝ) :
    (perimeterLaw C p).prod m =
      ENNReal.ofReal C • (base m).withDensity (powerWeight (-p)) := by
  rw [perimeterLaw,prod_withDensity_left (by fun_prop),
    ← withDensity_smul _ (powerWeight_meas _)]
  congr 1
  funext u
  exact ENNReal.ofReal_mul hC

def up (k : ℝ≥0) : Parameters → Parameters := Prod.map (fun x => (k:ℝ) * x) id
def down (k : ℝ≥0) : Parameters → Parameters := Prod.map (fun x => x / (k:ℝ)) id

theorem up_meas (k : ℝ≥0) : Measurable (up k) :=
  (measurable_const.mul measurable_id').prodMap measurable_id

theorem down_meas (k : ℝ≥0) : Measurable (down k) :=
  (measurable_id'.div_const _).prodMap measurable_id

theorem down_up {k : ℝ≥0} (hk : 0 < k) (u : Parameters) : down k (up k u) = u := by
  exact Prod.ext (mul_div_cancel_left₀ u.1 (NNReal.coe_ne_zero.mpr hk.ne')) rfl

theorem scaled_base (m : Measure Triple) [SFinite m] {C : ℝ} (hC : 0 ≤ C)
    {k : ℝ≥0} (hk : 0 < k) {β : ℝ} (hb : 0 < β) :
    ((perimeterLaw C (2 + 4/β^2)).prod m).map (up k) =
      ENNReal.ofReal (C * (k:ℝ) ^ (2 * boundaryCharge β / β)) •
        (base m).withDensity (powerWeight (-(2 + 4/β^2))) := by
  letI : SFinite (perimeterLaw C (2 + 4/β^2)) := by unfold perimeterLaw; infer_instance
  have ha : 0 < (k:ℝ) := hk
  rw [up,← Measure.map_prod_map _ _ (measurable_const.mul measurable_id') measurable_id,
    Measure.map_id,critical_perimeter_law C ha hb,base_density m (by positivity)]

def transport (k : ℝ≥0) (P : Parameters → ProbabilityMeasure State)
    (u : Parameters) : ProbabilityMeasure State :=
  (P (down k u)).map (continuous_stretch k).measurable.aemeasurable

theorem transport_meas (k : ℝ≥0) {P : Parameters → ProbabilityMeasure State}
    (hm : Measurable P) : Measurable (transport k P) := by
  apply Measurable.subtype_mk
  exact (Measure.measurable_map _ (continuous_stretch k).measurable).comp
    (measurable_subtype_coe.comp (hm.comp (down_meas k)))

theorem transport_law {k : ℝ≥0} (hk : 0 < k) {P : Parameters → ProbabilityMeasure State}
    (hm : Measurable P) (μ : Measure Parameters) :
    (family hm ∘ₘ μ).map (stretch k) =
      family (transport_meas k hm) ∘ₘ μ.map (up k) := by
  ext s hs
  rw [Measure.map_comp _ _ (continuous_stretch k).measurable,
    Measure.bind_apply hs (Kernel.aemeasurable _),
    Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_map ((family (transport_meas k hm)).measurable_coe hs) (up_meas k)]
  apply lintegral_congr
  intro u
  rw [Kernel.map_apply _ (continuous_stretch k).measurable]
  change ((P u).toMeasure.map (stretch k)) s = (transport k P (up k u)).toMeasure s
  rw [transport,ProbabilityMeasure.toMeasure_map,down_up hk]

theorem rescale_embedding (B : SmoothBasis) (t : Triple)
    (m : Measure Triple) [SFinite m] {C : ℝ} (hC : 0 ≤ C)
    {k : ℝ≥0} (hk : 0 < k) {β : ℝ} (hb : 0 < β)
    {J : H0 → Perimeter} (hJ : Measurable J)
    {P : Parameters → ProbabilityMeasure State} (hm : Measurable P)
    (he : leftLaw t (boundaryCharge β) hJ =
      family hm ∘ₘ ((perimeterLaw C (2 + 4/β^2)).prod m)) :
    leftLaw t (boundaryCharge β) ((continuous_dilate k).measurable.comp hJ) =
      ENNReal.ofReal (C * (k:ℝ) ^ (2 * boundaryCharge β / β)) •
        rightLaw (base m) (-(2 + 4/β^2)) (transport_meas k hm) := by
  rw [← left_stretch B t (charge_positive hb) hJ hk, he, transport_law hk hm,
    scaled_base m hC hk hb, Measure.comp_smul]
  rfl

theorem stretch_mass (k : ℝ≥0) (z : State) :
    mass (stretch k z) = (k:ℝ) * mass z := by
  change (((k • finite z.1.2).mass : ℝ≥0) : ℝ) = (k:ℝ) * ((finite z.1.2).mass : ℝ)
  rw [FiniteMeasure.mass,FiniteMeasure.smul_apply,smul_eq_mul,NNReal.coe_mul]
  rfl

theorem transport_parameters {k : ℝ≥0} (hk : 0 < k)
    {P : Parameters → ProbabilityMeasure State} (u : Parameters)
    (hs : atParameters (down k u) (P (down k u))) :
    atParameters u (transport k P u) := by
  rw [atParameters,transport,ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff (continuous_stretch k).measurable.aemeasurable
    ((isClosed_eq mass_cont (continuous_const (y := u.1))).inter
      (isClosed_eq continuous_snd (continuous_const (y := u.2)))).measurableSet).mpr
  filter_upwards [hs] with z hz
  refine ⟨?_,hz.2⟩
  change mass (stretch k z) = u.1
  rw [stretch_mass,hz.1]
  exact mul_div_cancel₀ u.1 (NNReal.coe_ne_zero.mpr hk.ne')

theorem test_of_law (t : Triple) {b : ℝ} (hb : 0 < b)
    {J : H0 → Perimeter} (hJ : Measurable J)
    {π : Measure Parameters} [SFinite π] (hp : ∀ᵐ u ∂π, 0 < u.1)
    {P : Parameters → ProbabilityMeasure State} (hm : Measurable P)
    {a r : ℝ} (ha : 0 < a)
    (he : leftLaw t b hJ = ENNReal.ofReal a • rightLaw π r hm)
    (n : ℕ) (f : State →ᵇ ℝ) :
    leftTest t n f b hJ = a * rightTest π n f r P := by
  letI := left_finite t hb hJ n
  have hi := window_integrable (leftLaw t b hJ) n f
  rw [he,integrable_smul_measure (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top] at hi
  rw [← left_localized t hb hJ,window_integral,he,integral_smul_measure,
    ENNReal.toReal_ofReal ha.le,smul_eq_mul]
  congr 1
  rw [rightLaw,Measure.comp_eq_comp_const_apply] at hi ⊢
  rw [Kernel.integral_comp hi,Kernel.const_apply,
    integral_withDensity_eq_integral_toReal_smul (powerWeight_meas _)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hp] with u hu
  rw [powerWeight,ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hu _).le,smul_eq_mul]
  rfl

theorem original_density (m : Measure Triple) [SFinite m] {a : ℝ} (ha : 0 ≤ a)
    {Q : Parameters → ProbabilityMeasure State} (hq : Measurable Q) :
    family hq ∘ₘ ((perimeterLaw a 3).prod m) =
      ENNReal.ofReal a • rightLaw (base m) (-3) hq := by
  rw [base_density m ha,Measure.comp_smul]
  rfl

/-- The critical identity from unscaled subcritical laws. The right-hand
input concerns a disk of length L/k and the three inverse marks. The
positive constant and the L^(-3) law are derived in the conclusion. -/
theorem critical_from_unscaled (B₀ : SmoothBasis)
    (t : Triple) {β : ℕ → ℝ} (hb : ∀ i, 0 < β i) (hβ : Tendsto β atTop (𝓝 2))
    (k : ℕ → ℝ≥0) (hkpos : ∀ i, 0 < k i) {J : ℕ → H0 → Perimeter} {K : H0 → Perimeter}
    (hJ : ∀ i, Measurable (J i)) (hK : Measurable K)
    (hj : ∀ i, ShiftLaw (boundaryCharge (β i)) (speed (boundaryCharge (β i)) (β i)) (J i))
    (hk : ShiftLaw 2 2 K)
    (h : CriticalLength.InProbability (source 1)
      (fun i y => dilate (k i) (J i (common (boundaryCharge (β i)) 0 y)))
      (fun y => K (common 2 0 y)))
    (ha : ∀ᵐ y ∂source 1, finite (K (common 2 0 y)) ≠ 0 ∧
      NoAtoms (finite (K (common 2 0 y))).toMeasure)
    (m : Measure Triple) [SFinite m] [NeZero m] [IsLocallyFiniteMeasure m]
    {P : ℕ → Parameters → ProbabilityMeasure State} {Q : Parameters → ProbabilityMeasure State}
    (hm : ∀ i, Measurable (P i)) (hq : Measurable Q)
    (hu : ∀ i u, 0 < u.1 → atParameters u (P i u))
    (ht : ∀ᵐ u ∂base m, Tendsto (fun i => transport (k i) (P i) u) atTop (𝓝 (Q u)))
    (C : ℕ → ℝ) (hC : ∀ i, 0 < C i)
    (he : ∀ i, leftLaw t (boundaryCharge (β i)) (hJ i) =
      family (hm i) ∘ₘ ((perimeterLaw (C i) (2 + 4/(β i)^2)).prod m)) :
    ∃ a : ℝ, 0 < a ∧
      Tendsto (fun i => C i * (k i : ℝ) ^ (2 * boundaryCharge (β i) / β i)) atTop (𝓝 a) ∧
      leftLaw t 2 hK = family hq ∘ₘ ((perimeterLaw a 3).prod m) ∧
      ∀ (B : SmoothBasis) (p : ℝ), 0 < p →
        (diskLaw B p 2).map (fullPair B K) =
          ((((family hq ∘ₘ ((perimeterLaw a 3).prod m)).map Prod.fst).prod
            (gaussianLaw B.e).toMeasure).map (addBulk p)) := by
  letI := base_nonzero m
  letI := base_local m
  have hs (i : ℕ) : ∀ᵐ u ∂base m, atParameters u (transport (k i) (P i) u) := by
    filter_upwards [base_positive m] with u hpos
    exact transport_parameters (hkpos i) u (hu i _ (div_pos hpos (hkpos i)))
  have he' (i : ℕ) := test_of_law t (charge_positive (hb i))
    ((continuous_dilate (k i)).measurable.comp (hJ i)) (base_positive m)
    (transport_meas (k i) (hm i))
    (mul_pos (hC i) (Real.rpow_pos_of_pos (show (0:ℝ) < k i from hkpos i)
      (2 * boundaryCharge (β i) / β i)))
    (rescale_embedding B₀ t m (hC i).le (hkpos i) (hb i) (hJ i) (hm i) (he i))
  obtain ⟨a,ha₀,hal,heq,hfull⟩ := critical_passage t hb hβ k hJ hK hj hk h ha
    (base m) (base_positive m) (fun i => transport_meas (k i) (hm i)) hq hs ht C he'
  refine ⟨a,ha₀,hal,heq.trans (original_density m ha₀.le hq).symm,?_⟩
  intro B p hp
  rw [original_density m ha₀.le hq,Measure.map_smul,Measure.prod_smul_left,Measure.map_smul]
  exact hfull B p hp

end DiskDet.CriticalLocalization

end
end
