import DiskDet.StripOrbit

/-! # A finite Gaussian comparison for the strip

The reference law in the comparison is a probability. It is obtained
from a centered harmonic sample, its length, and an independent
Dirichlet field. Restoring the exponential constant gives the infinite
law, with the same choice of length decoder.
-/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Strip
open Sobolev ModeChange MobiusChart CriticalLocalization PerimeterDraw NearCritical
open UniformEmbedding SequenceLaw TwoCharge
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 200000

def initial (a : ℝ) (J : H0 → Perimeter) (y : TwoCharge.Seq) : Pair :=
  let u := common (boundaryCharge a) 0 y
  (localCode u, J u)

theorem initial_meas (a : ℝ) {J : H0 → Perimeter} (hJ : Measurable J) :
    Measurable (initial a J) :=
  (measurable_localCode.prodMk hJ).comp (common_meas _ _)

def free (A : SmoothBasis) (a : ℝ) {J : H0 → Perimeter} (hJ : Measurable J) :
    ProbabilityMeasure Pair :=
  let ν : ProbabilityMeasure Pair :=
    ⟨(source 1).map (initial a J),Measure.isProbabilityMeasure_map (initial_meas a hJ).aemeasurable⟩
  (ν.prod (gaussianLaw A.e)).map (addBulk_meas (boundaryCharge a)).aemeasurable

theorem harmonic_slice {a : ℝ} (ha : 0 < a) {J : H0 → Perimeter} (hJ : Measurable J)
    (hs : ShiftLaw (boundaryCharge a) (a * boundaryCharge a / 2) J)
    (u : ℝ) {F : Pair → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y, F (readPair J (u,y)) ∂source (boundaryCharge a)) =
      ∫⁻ z, F (flow a u z) ∂(source 1).map (initial a J) := by
  let f : H0 → ℝ≥0∞ := fun v => F (localCode v,J v)
  have hf : Measurable f := hF.comp (measurable_localCode.prodMk hJ)
  have hu : Measurable (CriticalLocalization.shifted u) :=
    (Readout.measurable_field id harmonicImage).add measurable_const
  have hh : Measurable (flow a u) := by
    have hm := (flow_meas a).comp (show Measurable (fun z : Pair => (z,u)) from measurable_prodMk_right)
    simp only [Function.comp_def] at hm
    exact hm
  simp only [readPair]
  change (∫⁻ y, f (CriticalLocalization.shifted u y) ∂source (boundaryCharge a)) = _
  rw [← lintegral_map hf hu,shifted_law (charge_positive ha),lintegral_map hf (common_meas _ _),
    lintegral_map (show Measurable (fun z => F (flow a u z)) from hF.comp hh) (initial_meas a hJ)]
  apply lintegral_congr_ae
  filter_upwards [hs u] with y hy
  unfold f
  apply congrArg F
  refine Prod.ext ?_ hy
  simp only [flow,initial,common,map_add,map_smul,zero_smul,add_zero]

theorem free_integral (A : SmoothBasis) {a : ℝ} (ha : 0 < a)
    {J : H0 → Perimeter} (hJ : Measurable J)
    (hs : ShiftLaw (boundaryCharge a) (a * boundaryCharge a / 2) J)
    {F : Pair → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ w, F w ∂fullMeasure A a J) = ∫⁻ z, integralAt a F z ∂(free A a hJ).toMeasure := by
  let q := boundaryCharge a
  let G := (gaussianLaw A.e).toMeasure
  let T := fun z : Pair => ∫⁻ y, F (addBulk q (z,y)) ∂G
  have hm : Measurable (fun z => F (addBulk q z)) := hF.comp (addBulk_meas q)
  have ht : Measurable T := hm.lintegral_prod_right'
  letI : SFinite (constantLaw (boundaryCharge a)) := by unfold constantLaw; infer_instance
  have hv : Measurable (fun z : Pair × ℝ => F (flow a z.2 z.1)) := hF.comp (flow_meas a)
  rw [fullMeasure,← restore_disk A (charge_positive ha) (charge_positive ha) target hJ,
    left_marginal,lintegral_map hF (addBulk_meas q),lintegral_prod _ hm.aemeasurable]
  change (∫⁻ z, T z ∂((constantLaw q).prod (source q)).map (readPair J)) = _
  rw [lintegral_map ht (readPair_meas hJ),lintegral_prod _ (show Measurable
    (fun w => T (readPair J w)) from ht.comp (readPair_meas hJ)).aemeasurable]
  have hμ : (free A a hJ).toMeasure =
      (((source 1).map (initial a J)).prod G).map (addBulk q) := rfl
  rw [hμ]
  refine Eq.trans ?_ (lintegral_lintegral_swap hv.aemeasurable).symm
  apply lintegral_congr
  intro u
  have hu := hv.comp (show Measurable (fun z : Pair => (z,u)) from measurable_prodMk_right)
  simp only [Function.comp_def] at hu
  have hU : Measurable (fun w : Pair × H0 => F (flow a u (addBulk q w))) :=
    hu.comp (addBulk_meas q)
  rw [harmonic_slice ha hJ hs u ht,lintegral_map hu (addBulk_meas q),
    lintegral_prod _ hU.aemeasurable]
  apply lintegral_congr
  intro z
  apply lintegral_congr
  intro y
  apply congrArg F
  refine Prod.ext ?_ rfl
  simp only [flow,addBulk]
  abel

/-- Compare probability laws after removing the constant. The bias and
the Haar normalization are included in the identity. -/
def CenteredIdentity (A : SmoothBasis) (a D : ℝ) (P : ProbabilityMeasure Sample)
    (m : Sample → Triple → ℝ) {J : H0 → Perimeter} (hJ : Measurable J) : Prop :=
  ∀ F : Pair → ℝ≥0∞, Measurable F →
    (∫⁻ z, F z ∂(free A a hJ).toMeasure) = ENNReal.ofReal D * centeredIntegral a P m F

theorem raw_of_centered {A : SmoothBasis} {a D : ℝ} {P : ProbabilityMeasure Sample}
    {m : Sample → Triple → ℝ} {J : H0 → Perimeter} {hJ : Measurable J}
    (ha : 0 < a) (hp : ∀ᵐ x ∂P.toMeasure, 0 < x.1)
    (hs : ShiftLaw (boundaryCharge a) (a * boundaryCharge a / 2) J)
    (he : CenteredIdentity A a D P m hJ) :
    RawEmbedding a D P (fullMeasure A a J) := by
  intro F hF
  rw [free_integral A ha hJ hs hF,he _ (integralAt_meas a hF),remove_constant ha hp m hF]

theorem identify_centered (A : SmoothBasis) {a D : ℝ} {P : ProbabilityMeasure Sample}
    {m : Sample → Triple → ℝ} (ha : 0 < a) (hb : a < 2) (h : Valid a P)
    (he : CenteredIdentity A a D P m (Palm.radialJ_meas ha hb)) :
    0 < D ∧ D * scale a P = Palm.MarkLimit.Block.constantFamily A ⟨ha,hb.le⟩ ∧
      representative target (weyl_meas target) a (disk h) =
        combined A localCode (Palm.radialChart ha hb) := by
  have hd : 0 < D := by
    have hc := he (fun _ => 1) measurable_const
    by_contra! hD
    simp [ENNReal.ofReal_of_nonpos hD] at hc
  have hr := raw_of_centered ha h.positive (Palm.radialJ_shift ha hb) he
  have hx : a ∈ Ioc (0:ℝ) 2 := ⟨ha,hb.le⟩
  have hi := identify_full A hx h hd
    (by simpa only [Palm.MarkLimit.Block.lengthFamily,dif_pos hb] using hr)
  exact ⟨hd,hi.1,by simpa only [Palm.MarkLimit.Block.unitFamily,dif_pos hb] using hi.2⟩

end DiskDet.TripleAction.Strip
