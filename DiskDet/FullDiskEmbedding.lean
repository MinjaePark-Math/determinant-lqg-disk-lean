import DiskDet.InverseMarkHaar
import DiskDet.ChartDualTransport
import Mathlib.Topology.TietzeExtension
import DiskDet.DiskFields
import DiskDet.FullFieldGaussian
import DiskDet.BasisEnergy

/-! ## SelectedDiskLaw -/
section
/-!
# Selecting the three-point chart before changing the perimeter

Start with a law on the unscaled local harmonic field and a probability
measure on the boundary. Draw three samples once and use the normalized
Möbius map to choose the representative. Under equivariance for constant
shifts, this same representative works for every positive perimeter.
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

/-- Constant shifts commute with the Weyl pullback. -/
def RespectsConstants (T : FieldView) : Prop :=
  ∀ h g (c : ℝ), T (h + c • localCode oneImage,g) = T (h,g) + c • localCode oneImage

def disksAt (β : ℝ) (ν : ProbabilityMeasure Chart) : Disks :=
  fun L => atLength β L ν

theorem map_laws_measurable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {f : X × Y → Z} (hf : Measurable f) (ν : ProbabilityMeasure Y)
    {K : X → ProbabilityMeasure Z}
    (he : ∀ x, (K x).toMeasure = ν.toMeasure.map (fun y => f (x,y))) : Measurable K := by
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hv (x : X) : (K x).toMeasure s =
      ∫⁻ y, s.indicator (fun _ => (1 : ℝ≥0∞)) (f (x,y)) ∂ν.toMeasure := by
    rw [he,← lintegral_indicator_one hs]
    exact lintegral_map (measurable_const.indicator hs)
      (show Measurable (fun y => f (x,y)) from hf.comp measurable_prodMk_left)
  change Measurable (fun x => (K x).toMeasure s)
  simp_rw [hv]
  exact ((measurable_const.indicator hs).comp hf).lintegral_prod_right'

theorem disksAt_meas (β : ℝ) (ν : ProbabilityMeasure Chart) :
    Measurable (disksAt β ν) := by
  let f := fun z : ℝ × Chart => putLength z.1 (coefficients β z.1,z.2)
  have hv : Measurable (fun z : ℝ × Chart => asPerimeter z.2.2) :=
    (show Continuous asPerimeter from ProbabilityMeasure.toFiniteMeasure_continuous).measurable.comp
      measurable_snd.snd
  have hf : Measurable f := by
    apply Measurable.prodMk
    · simp only [coefficients]
      fun_prop
    · exact dilation_cont.measurable.comp (measurable_fst.real_toNNReal.prodMk hv)
  exact map_laws_measurable hf ν (fun L => atLength_eval β L ν)

def unitDraws : Kernel Chart Points :=
  iid.comap (fun z => asPerimeter z.2)
    ((show Continuous asPerimeter from ProbabilityMeasure.toFiniteMeasure_continuous).measurable.comp
      measurable_snd)

instance unitDraws_markov : IsMarkovKernel unitDraws := by unfold unitDraws; infer_instance

def unitRecords (ν : ProbabilityMeasure Chart) : ProbabilityMeasure (Chart × Points) :=
  ⟨ν.toMeasure ⊗ₘ unitDraws,⟨by rw [Measure.compProd_apply_univ,measure_univ]⟩⟩

def chartBoundary (t : Triple) (z : Triple × Perimeter) : ProbabilityMeasure BoundaryPoint :=
  (finite (push z.1 t z.2)).normalize

theorem chartBoundary_meas (t : Triple) : Measurable (chartBoundary t) :=
  measurable_normalize (show Continuous (fun z : Triple × Perimeter =>
    finite (push z.1 t z.2)) from push_cont continuous_fst continuous_const continuous_snd)

def unitImage (t : Triple) (T : FieldView) (β : ℝ) (z : Chart × Points) : Chart :=
  let r := cyclic t z.2
  let q := boundaryCharge β
  (q • T ((1/q) • z.1.1,r),chartBoundary t (r,asPerimeter z.1.2))

theorem unitImage_meas (t : Triple) {T : FieldView} (ht : Measurable T) (β : ℝ) :
    Measurable (unitImage t T β) := by
  have hv : Measurable (fun z : Chart × Points => asPerimeter z.1.2) :=
    (show Continuous asPerimeter from ProbabilityMeasure.toFiniteMeasure_continuous).measurable.comp
      measurable_fst.snd
  have hr : Measurable (fun z : Chart × Points => cyclic t z.2) := (cyclic_meas t).comp measurable_snd
  unfold unitImage
  apply Measurable.prodMk
  · exact measurable_const.smul (ht.comp ((measurable_const.smul measurable_fst.fst).prodMk hr))
  · exact (chartBoundary_meas t).comp (hr.prodMk hv)

def representative (t : Triple) {T : FieldView} (ht : Measurable T) (β : ℝ)
    (ν : ProbabilityMeasure Chart) : ProbabilityMeasure Chart :=
  (unitRecords ν).map (unitImage_meas t ht β).aemeasurable

theorem unit_push (p q : Triple) (ν : ProbabilityMeasure BoundaryPoint) :
    (finite (push p q (asPerimeter ν))).normalize.toFiniteMeasure =
      finite (push p q (asPerimeter ν)) := by
  let m := finite (push p q (asPerimeter ν))
  have h : m.mass = 1 := (push_mass p q _).trans ν.mass_toFiniteMeasure
  have e := m.self_eq_mass_smul_normalize
  rw [h,one_smul] at e
  exact e.symm

theorem select_at_length (t : Triple) {T : FieldView} (hc : RespectsConstants T)
    {β : ℝ} (hb : 0 < β) (L : ℝ) (z : Chart) (w : Points) :
    selectChart t T (putLength L (coefficients β L,z),w) =
      putLength L (coefficients β L,unitImage t T β (z,w)) := by
  let q := boundaryCharge β
  let c := 2/β * Real.log L
  let r := cyclic t w
  let h := localCode oneImage
  have hq : q ≠ 0 := (charge_positive hb).ne'
  apply Prod.ext
  · change T ((1/q) • (z.1 + c • h),r) =
      (1/q) • (q • T ((1/q) • z.1,r) + c • h)
    rw [smul_add,smul_smul,hc,smul_add,smul_smul,one_div,inv_mul_cancel₀ hq,one_smul,
      smul_smul]
  · change push r t (dilate L.toNNReal (asPerimeter z.2)) =
      dilate L.toNNReal (finite (push r t (asPerimeter z.2))).normalize.toFiniteMeasure
    rw [push_dilate,unit_push]
    rfl

theorem selected_all (t : Triple) {T : FieldView} (ht : Measurable T)
    (hc : RespectsConstants T) {β : ℝ} (hb : 0 < β) (ν : ProbabilityMeasure Chart)
    (L : ℝ) (hl : 0 < L) :
    selected t ht (disksAt β ν) L = atLength β L (representative t ht β ν) := by
  apply Subtype.ext
  rw [ProbabilityMeasure.val_eq_to_measure,ProbabilityMeasure.val_eq_to_measure]
  apply Measure.ext_of_lintegral
  intro F hF
  let G := fun z : Pair × Points => F (selectChart t T z)
  have hg : Measurable G := hF.comp (select_meas t ht)
  let H := fun x : Pair => ∫⁻ w, G (x,w) ∂iid x.2
  have hh : Measurable H := joint_test measurable_snd hg
  rw [selected,ProbabilityMeasure.toMeasure_map,lintegral_map hF (select_meas t ht)]
  change (∫⁻ z, G z ∂(samples (atLength β L ν)).toMeasure) = _
  rw [sample_integral _ hg]
  change (∫⁻ x, H x ∂(atLength β L ν).toMeasure) = _
  rw [atLength_eval,lintegral_map hh (put_meas β L),atLength_eval,
    representative,ProbabilityMeasure.toMeasure_map,Measure.map_map (put_meas β L)
      (unitImage_meas t ht β)]
  let P := (fun x => putLength L (coefficients β L,x)) ∘ unitImage t T β
  have hp : Measurable P := (put_meas β L).comp (unitImage_meas t ht β)
  rw [lintegral_map hF hp]
  refine Eq.trans ?_ (Measure.lintegral_compProd (μ := ν.toMeasure) (κ := unitDraws)
    (hF.comp hp)).symm
  apply lintegral_congr
  intro x
  change (∫⁻ w, G (putLength L (coefficients β L,x),w)
    ∂iid (dilate L.toNNReal (asPerimeter x.2))) = _
  rw [iid_dilate_all (Real.toNNReal_pos.mpr hl)]
  exact lintegral_congr fun w => congrArg F (select_at_length t hc hb L x w)


def PreservesHarmonic (T : FieldView) : Prop :=
  ∀ h g, LocalHarmonic h → LocalHarmonic (T (h,g))

theorem representative_harmonic (t : Triple) {T : FieldView} (ht : Measurable T)
    (hp : PreservesHarmonic T) (β : ℝ) {ν : ProbabilityMeasure Chart}
    (hh : ∀ᵐ z ∂ν.toMeasure, LocalHarmonic z.1) :
    ∀ᵐ z ∂(representative t ht β ν).toMeasure, LocalHarmonic z.1 := by
  rw [representative,ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff (unitImage_meas t ht β).aemeasurable
    (isClosed_localHarmonic.preimage continuous_fst).measurableSet).mpr
  have he : (unitRecords ν).toMeasure.map Prod.fst = ν.toMeasure :=
    Measure.fst_compProd _ unitDraws
  rw [← he] at hh
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hh] with z hz
  have hs {h : LocalDual} (c : ℝ) (hh : LocalHarmonic h) : LocalHarmonic (c • h) := by
    intro s
    rw [map_smul,hh s,smul_zero]
  exact hs _ (hp _ _ (hs _ hz))

theorem twoDraws_at (L β : ℝ) (z : Chart) :
    twoDraws (putLength L (coefficients β L,z)) =
      (draw.prod draw) (dilate L.toNNReal (asPerimeter z.2)) := rfl

theorem unit_separated (β : ℝ) {ν : ProbabilityMeasure Chart}
    (hd : ∀ᵐ z ∂ν.toMeasure, NoAtoms z.2.toMeasure) :
    separatedDraws (disksAt β ν) := by
  intro L hL
  letI : SecondCountableTopology Boundary :=
    (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
  apply Measure.ae_compProd_of_ae_ae
    (measurable_snd (isClosed_eq continuous_fst continuous_snd).measurableSet.compl)
  have hh : ∀ᵐ z ∂ν.toMeasure,
      ∀ᵐ p ∂twoDraws (putLength L (coefficients β L,z)), p.1 ≠ p.2 := by
    filter_upwards [hd] with z hz
    let v := asPerimeter z.2
    have hn : finite v ≠ 0 := z.2.toFiniteMeasure_nonzero
    letI : NoAtoms (finite v).toMeasure := hz
    have ha := (ChartLimit.noAtoms_iff_two_marks (draw v)).mp (diffuse_draw hn)
    rw [twoDraws_at,Kernel.prod_apply,draw_dilate (Real.toNNReal_pos.mpr hL)
      (ν := asPerimeter z.2) hn]
    exact ha
  rw [disksAt,atLength_eval]
  have he : MeasurableSet {p : Boundary × Boundary | ¬p.1 ≠ p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet.compl.compl
  have hmeas : MeasurableSet {x : Pair | ∀ᵐ p ∂twoDraws x, p.1 ≠ p.2} := by
    simp only [ae_iff]
    exact (twoDraws.measurable_coe he) (measurableSet_singleton 0)
  exact (ae_map_iff (put_meas β L).aemeasurable hmeas).mpr hh


/-- The input to this reduction uses only unit disk laws before marking.
The convergence assumption is on the combined field with the boundary
measure in the explicitly sampled three-point chart. -/
theorem from_unit_disks (B₀ : SmoothBasis) (t : Triple)
    {T : FieldView} (ht : Measurable T) (hact : ActionLaw t T)
    (hc : ∀ g, Continuous (fun x => T (x,g)))
    (hconst : RespectsConstants T) (hharm : PreservesHarmonic T)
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
      (centered (β i) (criticalScale (β i)) (representative t ht (β i) (ρ i)))) atTop (𝓝 μ))
    (C : ℕ → ℝ) (hC : ∀ i, 0 < C i)
    (he : ∀ i, Unmarked t (fieldView T) (disksAt (β i) (ρ i))
      (((constantLaw (boundaryCharge (β i))).prod (source (boundaryCharge (β i)))).map
        (readPair (J i))) (C i) (2 + 4/(β i)^2)) :
    ∃ (ν : ProbabilityMeasure Chart) (a : ℝ), 0 < a ∧
      μ = combined B₀ localCode ν ∧ (∀ᵐ z ∂ν.toMeasure, LocalHarmonic z.1) ∧
      Tendsto (fun i => C i * (criticalScale (β i) : ℝ) ^
        (2 * boundaryCharge (β i) / β i)) atTop (𝓝 a) ∧
      leftLaw t 2 hK = criticalMixture t ht ν a ∧
      ∀ (B : SmoothBasis) (p : ℝ), 0 < p →
        (diskLaw B p 2).map (fullPair B K) =
          ((((criticalMixture t ht ν a).map Prod.fst).prod
            (gaussianLaw B.e).toMeasure).map (addBulk p)) :=
  from_unmarked B₀ t ht hact hc hb hsub hβ hJ hK hj hk h ha
    (fun i => disksAt_meas (β i) (ρ i)) (fun i => unit_separated (β i) (hd i))
    (fun i => selected_all t ht hconst (hb i) (ρ i))
    (fun i => representative_harmonic t ht hharm (β i) (hh i)) hl C hC he

end DiskDet.TripleAction

end
end

/-! ## ChartWeylAction -/
section
/-! # The Weyl action on the local negative Sobolev space -/

open MeasureTheory Set Filter Topology Metric InnerProductSpace
open scoped ContDiff InnerProductSpace
noncomputable section
namespace DiskDet.TripleAction
open MobiusChart Sobolev HarmonicMass
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 80000

theorem deriv_closed_ne_zero (p q : Triple) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    deriv (normalize p q) z ≠ 0 := by
  have hc : z ∈ closure D := by rw [D,closure_ball 0 (by norm_num : (1:ℝ) ≠ 0)]; exact hz
  haveI : NeBot (𝓝[D] z) := mem_closure_iff_nhdsWithin_neBot.mp hc
  have hy : normalize p q z ∈ closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.mpr (maps p q (mem_closedBall_zero_iff.mp hz))
  have hd := analytic_closed p q hz
  have ht : ContinuousAt (fun x => deriv (normalize q p) (normalize p q x) *
      deriv (normalize p q) x) z :=
    ((analytic_closed q p hy).deriv.continuousAt.comp hd.continuousAt).mul hd.deriv.continuousAt
  have he : (fun x => deriv (normalize q p) (normalize p q x) *
      deriv (normalize p q) x) =ᶠ[𝓝[D] z] fun _ => 1 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have h : normalize q p ∘ normalize p q =ᶠ[𝓝 x] id := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy'
      exact normalize_inverse p q (mem_ball_zero_iff.mp hy').le
    have hh := h.deriv_eq
    rw [deriv_comp x ((differentiableOn_normalize q p).differentiableAt
      (isOpen_ball.mem_nhds (auto_map p q hx)))
      ((differentiableOn_normalize p q).differentiableAt (isOpen_ball.mem_nhds hx)),deriv_id] at hh
    exact hh
  have h := tendsto_nhds_unique ht.continuousWithinAt (tendsto_const_nhds.congr' he.symm)
  intro h0
  simp [h0] at h

def logTerm (p q : Triple) (x : ℂ) : ℝ := Real.log ‖deriv (normalize p q) x‖

theorem log_extension (p q : Triple) : ∃ F : C(ℂ, ℝ), EqOn F (logTerm p q) D := by
  have hd : ContinuousOn (deriv (normalize p q)) (closedBall (0 : ℂ) 1) :=
    fun _ hz => (analytic_closed p q hz).deriv.continuousAt.continuousWithinAt
  have hl : ContinuousOn (logTerm p q) (closedBall (0 : ℂ) 1) :=
    hd.norm.log (fun _ hz => norm_ne_zero_iff.mpr (deriv_closed_ne_zero p q hz))
  let f : C(closedBall (0 : ℂ) 1,ℝ) := ⟨_,continuousOn_iff_continuous_restrict.mp hl⟩
  obtain ⟨F,hF⟩ := f.exists_restrict_eq isClosed_closedBall
  exact ⟨F,fun z hz => DFunLike.congr_fun hF ⟨z,ball_subset_closedBall hz⟩⟩

def logField (p q : Triple) : H0 :=
  observe (plane (log_extension p q).choose (log_extension p q).choose.continuous)

theorem logField_harmonic (p q : Triple) : WeakHarmonic (logField p q) := by
  apply weakHarmonic_plane
  intro z hz
  have he : (log_extension p q).choose =ᶠ[𝓝 z] logTerm p q := by
    filter_upwards [isOpen_ball.mem_nhds hz] with x hx
    exact (log_extension p q).choose_spec hx
  exact (harmonicAt_congr_nhds he).mpr
    ((analytic_closed p q (ball_subset_closedBall hz)).deriv.harmonicAt_log_norm
      (deriv_normalize_ne_zero p q hz))

theorem logField_read (p q : Triple) (f : Test) :
    readTest f (logField p q) = ∫ x in D, logTerm p q x * f.val x := by
  rw [logField,read_plane]
  apply setIntegral_congr_fun measurableSet_ball
  intro z hz
  exact congrArg (fun a => a * f.val z) ((log_extension p q).choose_spec hz)

theorem logField_comp (t g k : Triple) :
    localCode (logField t (act t g k)) =
      pull k t (localCode (logField t g)) + localCode (logField t k) := by
  apply dual_ext
  intro f
  rw [map_add,localRead_code,logField_read,localRead_code,logField_read]
  unfold logField
  rw [pull_plane]
  let F := (log_extension t g).choose
  let K := (log_extension t k).choose
  have hK : (∫ x in D, logTerm t k x * f.val x) = ∫ x in D, K x * f.val x := by
    refine setIntegral_congr_fun measurableSet_ball (fun x hx => ?_)
    exact congrArg (fun a => a * f.val x) ((log_extension t k).choose_spec hx).symm
  have hF : IntegrableOn (fun x => F (normalize t k x) * f.val x) D :=
    (((F.continuous.comp_continuousOn (chart_continuous t k)).mul
      (smooth f).continuous.continuousOn).integrableOn_compact
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hi : IntegrableOn (fun x => K x * f.val x) D :=
    ((K.continuous.mul (smooth f).continuous).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  rw [hK,← integral_add hF hi]
  apply setIntegral_congr_fun measurableSet_ball
  intro x hx
  dsimp only [logTerm,F,K]
  rw [(log_extension t g).choose_spec (auto_map t k hx),(log_extension t k).choose_spec hx,
    log_cocycle t g k (mem_ball_zero_iff.mp hx),add_mul]
  rfl

/-- The field here is the Weyl field W, already divided by its charge. -/
def weyl (t : Triple) : FieldView :=
  fun z => pull z.2 t z.1 + localCode (logField t z.2)

theorem weyl_action (t : Triple) : ActionLaw t (weyl t) := by
  intro u g k
  simp only [weyl,map_add,pull_comp,logField_comp,add_assoc]

theorem weyl_cont (t g : Triple) : Continuous (fun u => weyl t (u,g)) :=
  (pull g t).continuous.add (continuous_const (y := localCode (logField t g)))

theorem weyl_constants (t : Triple) : RespectsConstants (weyl t) := by
  intro u g c
  change pull g t (u + c • localCode oneImage) + localCode (logField t g) =
    pull g t u + localCode (logField t g) + c • localCode oneImage
  rw [map_add,map_smul,pull_one,add_right_comm]

theorem weyl_harmonic (t : Triple) : PreservesHarmonic (weyl t) := by
  intro u g hu f
  have hl := (localHarmonic_code _).mpr (logField_harmonic t g)
  rw [weyl,map_add,pull_harmonic g t hu f,hl f,zero_add]

theorem chart_integral_meas {F : Triple → ℂ → ℝ}
    (hc : ∀ z ∈ D, Continuous (fun g => F g z)) (hm : ∀ g, ContinuousOn (F g) D) :
    Measurable (fun g => ∫ z in D, F g z) := by
  have h : Measurable (Function.uncurry (fun (g : Triple) (z : D) => F g z)) :=
    measurable_uncurry_of_continuous_of_measurable (fun z => hc _ z.property)
      (fun g => (continuousOn_iff_continuous_restrict.mp (hm g)).measurable)
  have hi (z : ℂ) : D.indicator id z ∈ D := by
    by_cases hz : z ∈ D
    · rw [indicator_of_mem hz]; exact hz
    · rw [indicator_of_notMem hz]; exact mem_ball_self zero_lt_one
  let r : ℂ → D := fun z => ⟨_,hi z⟩
  have hr : Measurable r := (measurable_id.indicator measurableSet_ball).subtype_mk
  have hm' : Measurable (Function.uncurry (fun (g : Triple) (z : ℂ) => F g (r z))) :=
    h.comp (measurable_fst.prodMk (hr.comp measurable_snd))
  have he : (fun g => ∫ z in D, F g z) = fun g => ∫ z in D, F g (r z) := by
    funext g
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    change F g z = F g (D.indicator id z)
    rw [indicator_of_mem hz]; rfl
  rw [he]
  exact hm'.stronglyMeasurable.integral_prod_right.measurable

theorem logField_read_meas (t : Triple) (f : Test) :
    Measurable (fun g => readTest f (logField t g)) := by
  simp_rw [logField_read]
  apply chart_integral_meas
  · intro z hz
    have hc : Continuous (fun g => logTerm t g z) :=
      continuous_iff_continuousAt.mpr fun g =>
        tendsto_log_norm_inverse_deriv tendsto_id tendsto_const_nhds hz
    exact hc.mul continuous_const
  · intro g
    have hc : ContinuousOn (logTerm t g) D :=
      (log_extension t g).choose.continuous.continuousOn.congr
        (log_extension t g).choose_spec.symm
    exact hc.mul (smooth f).continuous.continuousOn

theorem coordinates_meas {X : Type*} [MeasurableSpace X] {F : X → H0}
    (h : ∀ f : Test, Measurable (fun x => readTest f (F x))) : Measurable F := by
  obtain ⟨e,b,he⟩ := exists_smooth_hilbertBasis
  let S := fun (n : ℕ) (x : X) => ∑ i ∈ Finset.range n, b.repr (F x) i • b i
  apply measurable_of_tendsto_metrizable (f := S)
  · intro n
    apply Finset.measurable_sum
    intro i _
    simp only [HilbertBasis.repr_apply_apply,he]
    exact (h (e i)).smul measurable_const
  · exact tendsto_pi_nhds.mpr fun x => (b.hasSum_repr (F x)).tendsto_sum_nat

theorem density_coordinate (t g : Triple) (f e : Test) :
    readTest e (onDensity g t (into f)) =
      (2 * Real.pi)⁻¹ * ∫ z in D, (negativeLap e).val (normalize t g z) * f.val z := by
  rw [onDensity_into]
  change ⟪into e,into (densityTest g t f)⟫_ℝ = _
  rw [real_inner_comm,← coefficient_bulk,← plane_values]
  simp only [coefficient,ContinuousLinearMap.smul_apply,smul_eq_mul,read_plane]
  rw [← test_change g t f (negativeLap e).val]
  simp only [mul_comm]

theorem density_into_meas (t : Triple) (f : Test) :
    Measurable (fun g => onDensity g t (into f)) := by
  apply coordinates_meas
  intro e
  simp_rw [density_coordinate]
  apply Measurable.const_mul
  apply chart_integral_meas
  · intro z hz
    exact ((smooth _).continuous.comp (continuous_eval continuous_const continuous_id
      continuous_const (fun _ => (mem_ball_zero_iff.mp hz).le))).mul continuous_const
  · intro g
    exact ((smooth _).continuous.comp_continuousOn ((chart_continuous t g).mono ball_subset_closedBall)).mul (smooth f).continuous.continuousOn

theorem adjoint_meas (t : Triple) :
    Measurable (fun z : H0 × Triple => (onDensity z.2 t).adjoint z.1) := by
  apply coordinates_meas
  intro f
  change Measurable (fun z : H0 × Triple => ⟪into f,(onDensity z.2 t).adjoint z.1⟫_ℝ)
  simp_rw [ContinuousLinearMap.adjoint_inner_right]
  have h : Continuous (fun z : H0 × H0 => ⟪z.1,z.2⟫_ℝ) := continuous_fst.inner continuous_snd
  exact h.measurable.comp (((density_into_meas t f).comp measurable_snd).prodMk measurable_fst)

theorem code_limit (u : LocalDual) :
    Tendsto (fun n => localCode (u.val n)) atTop (𝓝 u) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro m
  exact tendsto_const_nhds.congr' ((eventually_ge_atTop m).mono fun n hn =>
    (u.property m n hn).symm)

theorem stage_meas {F : Triple → H0 →L[ℝ] H0}
    (hF : Measurable (fun z : H0 × Triple => F z.2 z.1)) (n : ℕ) :
    Measurable (fun z : LocalDual × Triple => localCode (F z.2 (z.1.val n))) := by
  have hc : Continuous (fun z : LocalDual × Triple => (z.1.val n,z.2)) :=
    ((continuous_apply n).comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd
  exact measurable_localCode.comp (hF.comp hc.measurable)

theorem pull_meas (t : Triple) :
    Measurable (fun z : LocalDual × Triple => pull z.2 t z.1) := by
  let S := fun (n : ℕ) (z : LocalDual × Triple) =>
    localCode ((onDensity z.2 t).adjoint (z.1.val n))
  apply measurable_of_tendsto_metrizable (f := S)
  · exact stage_meas (F := fun g => (onDensity g t).adjoint) (adjoint_meas t)
  · apply tendsto_pi_nhds.mpr
    intro z
    exact ((pull z.2 t).continuous.continuousAt.tendsto.comp (code_limit z.1)).congr'
      (Eventually.of_forall fun n => pull_code z.2 t (z.1.val n))

theorem weyl_meas (t : Triple) : Measurable (weyl t) :=
  (pull_meas t).add (measurable_localCode.comp
    ((coordinates_meas (logField_read_meas t)).comp measurable_snd))

open CriticalLocalization PerimeterDraw UniformEmbedding ModeChange NearCritical SequenceLaw TwoCharge
attribute [local instance] perimeter_countable perimeter_pseudo
attribute [local instance] ModeChange.TranslationTail.boundarySecondCountable
  ModeChange.TranslationTail.boundaryBorel

/-- Reduction with the actual Weyl action. The hypotheses concern the disk
and chaos laws, with no postulated action on fields. -/
theorem from_unit_weyl (B₀ : SmoothBasis) (t : Triple)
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
    (he : ∀ i, Unmarked t (fieldView (weyl t)) (disksAt (β i) (ρ i))
      (((constantLaw (boundaryCharge (β i))).prod (source (boundaryCharge (β i)))).map
        (readPair (J i))) (C i) (2 + 4/(β i)^2)) :
    ∃ (ν : ProbabilityMeasure Chart) (a : ℝ), 0 < a ∧
      μ = combined B₀ localCode ν ∧ (∀ᵐ z ∂ν.toMeasure, LocalHarmonic z.1) ∧
      Tendsto (fun i => C i * (criticalScale (β i) : ℝ) ^
        (2 * boundaryCharge (β i) / β i)) atTop (𝓝 a) ∧
      leftLaw t 2 hK = criticalMixture t (weyl_meas t) ν a ∧
      ∀ (B : SmoothBasis) (p : ℝ), 0 < p →
        (diskLaw B p 2).map (fullPair B K) =
          ((((criticalMixture t (weyl_meas t) ν a).map Prod.fst).prod
            (gaussianLaw B.e).toMeasure).map (addBulk p)) :=
  from_unit_disks B₀ t (weyl_meas t) (weyl_action t) (weyl_cont t)
    (weyl_constants t) (weyl_harmonic t) hb hsub hβ hJ hK hj hk h ha hd hh hl C hC he

end DiskDet.TripleAction

end
end

/-! ## ChartBulkInvariance -/
section
/-! # Invariance of the zero-boundary GFF under a change of disk chart

Compute the characteristic function of the project's actual gaussianLaw.
The inverse Laplacian intertwines the density transport and the scalar
Dirichlet isometry, so its characteristic exponent is unchanged.
-/

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped InnerProductSpace
noncomputable section
namespace DiskDet.TripleAction
open Sobolev MobiusChart HarmonicMass TwoCharge SequenceLaw
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

def potential : H0 →L[ℝ] H0 := observe.comp toL2

theorem potential_self_adjoint (u : H0) : potential.adjoint u = potential u := by
  rw [potential,ContinuousLinearMap.adjoint_comp,observe,ContinuousLinearMap.adjoint_adjoint]

theorem potential_bulk (B : SmoothBasis) (i : ℕ) : potential (into (B.e i)) = bulk B.e i := by
  rw [potential,ContinuousLinearMap.comp_apply,toL2_into]
  rfl

theorem potential_read (f g : Test) : readTest f (potential (into g)) =
    ∫ z in D, g.val z * f.val z := by
  rw [potential,ContinuousLinearMap.comp_apply,toL2_into,← plane_values,read_plane]

theorem potential_intertwine (p q : Triple) (u : H0) :
    potential (onDensity p q u) = onScalar p q (potential u) := by
  have h : potential ∘ (onDensity p q) = (onScalar p q) ∘ potential := by
    apply dense_into.equalizer (potential.continuous.comp (onDensity p q).continuous)
      ((onScalar p q).continuous.comp potential.continuous)
    funext g
    simp only [Function.comp_apply,onDensity_into]
    apply localCode_injective
    apply dual_ext
    intro f
    rw [localRead_code,localRead_code,potential_read]
    have hi : readTest f (onScalar p q (potential (into g))) =
        readTest (scalarTest q p f) (potential (into g)) := by
      have a := (dirichletEquiv p q).inner_map_map (onScalar q p (into f)) (potential (into g))
      change ⟪onScalar p q (onScalar q p (into f)),onScalar p q (potential (into g))⟫_ℝ =
        ⟪onScalar q p (into f),potential (into g)⟫_ℝ at a
      rw [onScalar_inverse,onScalar_into] at a
      exact a
    rw [hi,potential_read]
    have h1 := test_change p q g f.val
    simp_rw [mul_comm (f.val _) ((densityTest p q g).val _)] at h1
    rw [h1]
    -- The scalar test is a zero extension. Only its disk values enter the integral.
    apply setIntegral_congr_fun measurableSet_ball
    intro z hz
    dsimp only
    rw [scalar_eval _ _ _ hz,mul_comm]
  exact congrFun h u

theorem gff_variance (B : SmoothBasis) (t : H0) :
    (∑' j, ⟪bulk B.e j,t⟫_ℝ ^ 2) = ‖potential t‖ ^ 2 := by
  let b : HilbertBasis ℕ ℝ H0 := HilbertBasis.mk B.ortho B.total.ge
  have he (i : ℕ) : b i = into (B.e i) := congrFun (HilbertBasis.coe_mk B.ortho B.total.ge) i
  have hv := BasisEnergy.covariance_hasSum potential b t t
  rw [potential_self_adjoint,real_inner_self_eq_norm_sq] at hv
  rw [← hv.tsum_eq]
  apply tsum_congr
  intro i
  rw [he,potential_bulk,sq,real_inner_comm t]

theorem gff_char (B : SmoothBasis) (t : H0) :
    charFun (gaussianLaw B.e).toMeasure t = Complex.exp (-(↑(‖potential t‖ ^ 2) : ℂ) / 2) := by
  rw [← gff_variance B]
  change charFun ((source 1).map (Readout.field id (bulk B.e))) t = _
  rw [standard_source,charFun_eq_charFunDual_toDualMap,charFunDual_eq_charFun_map_one,
    FullField.projected_standard (bulk B.e) (bulk_summable B.e B.ortho),charFun_gaussianReal]
  simp [toDualMap_apply,real_inner_comm t,neg_div]

theorem gff_preserving (p q : Triple) (B C : SmoothBasis) :
    MeasurePreserving (onDensity p q).adjoint (gaussianLaw B.e).toMeasure
      (gaussianLaw C.e).toMeasure := by
  refine ⟨(onDensity p q).adjoint.continuous.measurable,?_⟩
  apply Measure.ext_of_charFun
  funext t
  have he : charFun ((gaussianLaw B.e).toMeasure.map (onDensity p q).adjoint) t =
      charFun (gaussianLaw B.e).toMeasure (onDensity p q t) := by
    rw [charFun_apply,charFun_apply,integral_map (by fun_prop) (by fun_prop)]
    simp_rw [ContinuousLinearMap.adjoint_inner_left]
  rw [he,gff_char,gff_char,potential_intertwine]
  have hn : ‖onScalar p q (potential t)‖ = ‖potential t‖ := (dirichletEquiv p q).norm_map _
  rw [hn]

theorem gff_local (p q : Triple) (B C : SmoothBasis) :
    (gaussianLaw B.e).toMeasure.map (pull p q ∘ localCode) =
      (gaussianLaw C.e).toMeasure.map localCode := by
  rw [← (gff_preserving p q B C).map_eq,
    Measure.map_map measurable_localCode (onDensity p q).adjoint.continuous.measurable]
  exact congrArg (Measure.map · (gaussianLaw B.e).toMeasure) (funext (pull_code p q))


variable {X : Type*} [MeasurableSpace X]

def rotateBulk (t : Triple) (g : X → Triple) (z : X × H0) : X × H0 :=
  (z.1,(onDensity (g z.1) t).adjoint z.2)

theorem rotateBulk_meas (t : Triple) {g : X → Triple} (hg : Measurable g) :
    Measurable (rotateBulk t g) := by
  apply measurable_fst.prodMk
  simpa only [Function.comp_def] using (adjoint_meas t).comp
    ((measurable_snd : Measurable (@Prod.snd X H0)).prodMk (hg.comp measurable_fst))

/-- The chart can depend on the entire non-bulk record, including the marks.
The first coordinate is retained, so this gives independence for probability
laws and the product identity for sigma-finite embedding measures. -/
theorem random_gff (t : Triple) {g : X → Triple} (hg : Measurable g)
    (μ : Measure X) [SFinite μ] (B C : SmoothBasis) :
    MeasurePreserving (rotateBulk t g) (μ.prod (gaussianLaw B.e).toMeasure)
      (μ.prod (gaussianLaw C.e).toMeasure) := by
  have hr := rotateBulk_meas t hg
  refine ⟨hr,?_⟩
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF hr,lintegral_prod _ (show Measurable (fun a => F (rotateBulk t g a)) from hF.comp hr).aemeasurable,
    lintegral_prod _ hF.aemeasurable]
  apply lintegral_congr
  intro x
  have hp := gff_preserving (g x) t B C
  have hs : Measurable (fun y => F (x,y)) := hF.comp measurable_prodMk_left
  rw [← hp.map_eq]
  exact (lintegral_map hs hp.measurable).symm

theorem restore_random (t : Triple) {g : X → Triple} (hg : Measurable g)
    {u : X → LocalDual} (hu : Measurable u) (c : ℝ)
    (μ : Measure X) [SFinite μ] (B C : SmoothBasis) :
    (μ.prod (gaussianLaw B.e).toMeasure).map (fun z =>
      (z.1,weyl t (u z.1 + c • localCode z.2,g z.1))) =
    (μ.prod (gaussianLaw C.e).toMeasure).map (fun z =>
      (z.1,weyl t (u z.1,g z.1) + c • localCode z.2)) := by
  have hw := (weyl_meas t).comp (hu.prodMk hg)
  have hm : Measurable (fun z : X × H0 =>
      (z.1,weyl t (u z.1,g z.1) + c • localCode z.2)) :=
    measurable_fst.prodMk ((hw.comp measurable_fst).add
      (measurable_const.smul (measurable_localCode.comp measurable_snd)))
  have hp := random_gff t hg μ B C
  rw [← hp.map_eq,Measure.map_map hm hp.measurable]
  apply Measure.map_congr
  filter_upwards with z
  simp only [Function.comp_apply,rotateBulk,weyl,map_add,map_smul,pull_code]
  rw [add_right_comm]

end DiskDet.TripleAction

end
end

/-! ## MarkedMixture -/
section
/-! # The harmonic mixture as a product law in automorphism coordinates

The automorphism parameter is its image of the reference triple. The
three marks are inverse images. The transformation from image Haar to
inverse Haar is explicit and does not use invariance under inversion.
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

abbrev Record := Parameters × Chart

def baseRecord (β : ℝ) (r : Record) : Pair := putLength r.1.1 (coefficients β r.1.1,r.2)

def chartRecord (t : Triple) (β : ℝ) (r : Record) : State :=
  (viewPair t (fieldView (weyl t)) (baseRecord β r) r.1.2,pre t t r.1.2)

def records (t : Triple) (C d : ℝ) (ν : ProbabilityMeasure Chart) : Measure Record :=
  ((perimeterLaw C d).prod (imageHaar t)).prod ν.toMeasure

instance records_finite (t : Triple) (C d : ℝ) (ν : ProbabilityMeasure Chart) :
    SFinite (records t C d ν) := by unfold records perimeterLaw; infer_instance

theorem record_meas (t : Triple) (β : ℝ) : Measurable (chartRecord t β) :=
  ((view_meas t (fieldView_meas (weyl_meas t))).comp
    ((length_measurable β).prodMk measurable_fst.snd)).prodMk
      ((pre_cont t t).measurable.comp measurable_fst.snd)

theorem embed_pre (t g : Triple) (x : Pair) :
    embed t (weyl t) (pre t t g) x =
      (viewPair t (fieldView (weyl t)) x g,pre t t g) := by
  have hh := push_factor t t (pre t t g) x.2
  rw [pre_swap,push_chain] at hh
  simp only [embed,viewPair,fieldView,pre_swap,hh]

theorem chartRecord_integral (t : Triple) (β C d : ℝ) (ν : ProbabilityMeasure Chart)
    {F : State → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ r, F (chartRecord t β r) ∂records t C d ν) =
      ∫⁻ L, ∫⁻ g, ∫⁻ x, F (chartRecord t β ((L,g),x)) ∂ν.toMeasure
        ∂imageHaar t ∂perimeterLaw C d := by
  have hm : Measurable (fun r => F (chartRecord t β r)) := hf.comp (record_meas t β)
  rw [records,lintegral_prod _ hm.aemeasurable,
    lintegral_prod _ hm.lintegral_prod_right'.aemeasurable]

/-- This hypothesis only specifies the conditional harmonic law at positive length. -/
def chartsOf (t : Triple) (β : ℝ) (ν : ProbabilityMeasure Chart)
    (P : Parameters → ProbabilityMeasure State) : Prop :=
  ∀ L, 0 < L → ∀ u, (P (L,u)).toMeasure =
    (atLength β L ν).toMeasure.map (embed t (weyl t) u)

theorem harmonic_product (t : Triple) (β C d : ℝ) (ν : ProbabilityMeasure Chart)
    {P : Parameters → ProbabilityMeasure State} (hm : Measurable P)
    (hp : chartsOf t β ν P) :
    family hm ∘ₘ ((perimeterLaw C d).prod (inverseHaar t)) =
      (records t C d ν).map (chartRecord t β) := by
  apply Measure.ext_of_lintegral
  intro F hf
  have hk : Measurable (fun u => ∫⁻ z, F z ∂family hm u) := hf.lintegral_kernel
  rw [Measure.lintegral_bind (family hm).aemeasurable hf.aemeasurable,
    lintegral_prod _ hk.aemeasurable,lintegral_map hf (record_meas t β),
    chartRecord_integral t β C d ν hf]
  apply lintegral_congr_ae
  have hL : ∀ᵐ L ∂perimeterLaw C d, 0 < L :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hL] with L h
  have hu : Measurable (fun u => ∫⁻ z, F z ∂family hm (L,u)) :=
    hk.comp measurable_prodMk_left
  rw [inverseHaar,lintegral_map hu (pre_cont t t).measurable]
  apply lintegral_congr
  intro g
  change (∫⁻ z, F z ∂(P (L,pre t t g)).toMeasure) = _
  rw [hp L h,lintegral_map hf (embed_meas t (weyl_meas t) _),atLength_eval]
  rw [lintegral_map (show Measurable (fun x => F (embed t (weyl t) (pre t t g) x)) from
    hf.comp (embed_meas t (weyl_meas t) _)) (put_meas β L)]
  apply lintegral_congr
  intro x
  rw [embed_pre]
  rfl

theorem critical_product (t : Triple) (ν : ProbabilityMeasure Chart) (a : ℝ) :
    criticalMixture t (weyl_meas t) ν a = (records t a 3 ν).map (chartRecord t 2) :=
  harmonic_product t 2 a 3 ν (chart_meas t (weyl_meas t) ν)
    (fun _ _ _ => ProbabilityMeasure.toMeasure_map _ _)

theorem selected_product (t : Triple) (β C d : ℝ) (ν : ProbabilityMeasure Chart)
    (hb : 0 < β) :
    family (measurable_slice t (fieldView_meas (weyl_meas t)) (disksAt_meas β ν)) ∘ₘ
        ((perimeterLaw C d).prod (inverseHaar t)) =
      (records t C d (representative t (weyl_meas t) β ν)).map (chartRecord t β) := by
  apply harmonic_product
  intro L hL u
  rw [slice_factor t (weyl_meas t) (weyl_action t)]
  exact congrArg (fun v : ProbabilityMeasure Pair => v.toMeasure.map (embed t (weyl t) u))
    (selected_all t (weyl_meas t) (weyl_constants t) hb ν L hL)

/-- No assumption on an already marked disk law is used here. -/
theorem subcritical_product (t : Triple) {β : ℝ} (hb : 0 < β)
    {ν : ProbabilityMeasure Chart} (hd : ∀ᵐ z ∂ν.toMeasure, NoAtoms z.2.toMeasure)
    {J : H0 → Perimeter} (hJ : Measurable J) {C d : ℝ}
    (he : Unmarked t (fieldView (weyl t)) (disksAt β ν)
      (((constantLaw (boundaryCharge β)).prod (source (boundaryCharge β))).map
        (readPair J)) C d) :
    leftLaw t (boundaryCharge β) hJ =
      (records t C d (representative t (weyl_meas t) β ν)).map (chartRecord t β) := by
  have hm := mass_from_selected t (weyl_meas t)
    (selected_all t (weyl_meas t) (weyl_constants t) hb ν)
  rw [← selected_product t β C d ν hb]
  apply marked_embedding t (fieldView_meas (weyl_meas t)) (disksAt_meas β ν) hm (diffuse_from_draws (unit_separated β hd))
  rw [left_marginal]
  exact he

def restoreState (p : ℝ) (z : State × H0) : State := (addBulk p (z.1.1,z.2),z.1.2)

theorem restoreState_meas (p : ℝ) : Measurable (restoreState p) :=
  ((addBulk_meas p).comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd

def bulkTest (B : SmoothBasis) (p : ℝ) (F : State → ℝ≥0∞) (s : State) :=
  ∫⁻ y, F (restoreState p (s,y)) ∂(gaussianLaw B.e).toMeasure

theorem bulkTest_meas (B : SmoothBasis) (p : ℝ) {F : State → ℝ≥0∞} (hf : Measurable F) :
    Measurable (bulkTest B p F) :=
  (hf.comp (restoreState_meas p)).lintegral_prod_right'

/-- Marking uses only the perimeter, so it commutes with Gaussian restoration. -/
theorem mark_restore (t : Triple) (B : SmoothBasis) (p : ℝ) {F : State → ℝ≥0∞}
    (hf : Measurable F) (x : Pair) :
    markTest t (bulkTest B p F) x =
      ∫⁻ y, markTest t F (addBulk p (x,y)) ∂(gaussianLaw B.e).toMeasure := by
  have hm : Measurable (fun z : Points × H0 => F (restoreState p ((x,cyclic t z.1),z.2))) :=
    hf.comp ((restoreState_meas p).comp
      ((measurable_const.prodMk ((cyclic_meas t).comp measurable_fst)).prodMk measurable_snd))
  exact lintegral_lintegral_swap hm.aemeasurable

theorem full_left (t : Triple) (B : SmoothBasis) {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    {J : H0 → Perimeter} (hJ : Measurable J) {F : State → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ w, markTest t F (fullPair B J w) ∂diskLaw B p b) =
      ∫⁻ z, bulkTest B p F z ∂leftLaw t b hJ := by
  have hm : Measurable (fullPair B J) :=
    measurable_localCode.prodMk (hJ.comp (measurable_extractHarmonic B.e))
  have hk := markTest_meas t hf
  have hr : Measurable (fun z => markTest t F (addBulk p z)) := hk.comp (addBulk_meas p)
  rw [← lintegral_map hk hm,← restore_disk B hp hb t hJ,lintegral_map hk (addBulk_meas p),
    lintegral_prod _ hr.aemeasurable,left_marked t b hJ (bulkTest_meas B p hf)]
  exact lintegral_congr (fun x => (mark_restore t B p hf x).symm)

end DiskDet.TripleAction

end
end

/-! ## FullDiskEmbedding -/
section
/-! # Restoring the independent zero-boundary field in Appendix B

The perimeter measure and marks travel with the harmonic field. The
independent GFF can be inserted before re-embedding, for every bulk
charge, without altering the perimeter exponent or normalization.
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

def fullAt (B : SmoothBasis) (p β L : ℝ) (ν : ProbabilityMeasure Chart) : Measure Pair :=
  ((atLength β L ν).toMeasure.prod (gaussianLaw B.e).toMeasure).map (addBulk p)

instance fullAt_prob (B : SmoothBasis) (p β L : ℝ) (ν : ProbabilityMeasure Chart) :
    IsProbabilityMeasure (fullAt B p β L ν) :=
  Measure.isProbabilityMeasure_map (addBulk_meas p).aemeasurable

def reembed (t g : Triple) (x : Pair) : State :=
  (viewPair t (fieldView (weyl t)) x g, pre t t g)

theorem reembed_meas (t g : Triple) : Measurable (reembed t g) :=
  ((view_meas t (fieldView_meas (weyl_meas t))).comp measurable_prodMk_right).prodMk
    measurable_const

theorem reembed_joint (t : Triple) : Measurable (Function.uncurry (reembed t)) :=
  ((view_meas t (fieldView_meas (weyl_meas t))).comp measurable_swap).prodMk
    ((pre_cont t t).measurable.comp measurable_fst)

theorem move_bulk (t g : Triple) (B A : SmoothBasis) (p : ℝ) (ρ : ProbabilityMeasure Pair)
    {F : State → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, bulkTest B p F (reembed t g x) ∂ρ.toMeasure) =
      ∫⁻ x, F (reembed t g x) ∂(ρ.toMeasure.prod (gaussianLaw A.e).toMeasure).map (addBulk p) := by
  let H := fun z : Pair × LocalDual => F ((z.2,push g t z.1.2),pre t t g)
  have hh : Measurable H :=
    hf.comp ((measurable_snd.prodMk
      (push_cont continuous_const continuous_const continuous_fst.snd).measurable).prodMk
        measurable_const)
  let R := fun z : Pair × H0 => (z.1,weyl t (z.1.1,g) + (1/p) • localCode z.2)
  let S := fun z : Pair × H0 => (z.1,weyl t (z.1.1 + (1/p) • localCode z.2,g))
  have hr : Measurable R :=
    measurable_fst.prodMk (((weyl_cont t g).measurable.comp measurable_fst.fst).add
      (measurable_const.smul (measurable_localCode.comp measurable_snd)))
  have hs : Measurable S :=
    measurable_fst.prodMk ((weyl_cont t g).measurable.comp (measurable_fst.fst.add
      (measurable_const.smul (measurable_localCode.comp measurable_snd))))
  have he : (ρ.toMeasure.prod (gaussianLaw A.e).toMeasure).map S =
      (ρ.toMeasure.prod (gaussianLaw B.e).toMeasure).map R :=
    restore_random t measurable_const measurable_fst (1/p) ρ.toMeasure A B
  have hu : Measurable (fun x => F (reembed t g x)) := hf.comp (reembed_meas t g)
  have hv : Measurable (fun z => H (R z)) := hh.comp hr
  rw [lintegral_map hu (addBulk_meas p)]
  calc
    _ = ∫⁻ w, H w ∂(ρ.toMeasure.prod (gaussianLaw B.e).toMeasure).map R := by
      rw [lintegral_map hh hr,lintegral_prod _ hv.aemeasurable]
      rfl
    _ = _ := by rw [← he,lintegral_map hh hs]; rfl

theorem fullAt_test (B : SmoothBasis) (p β L : ℝ) (ν : ProbabilityMeasure Chart)
    {F : Pair → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, F x ∂fullAt B p β L ν) =
      ∫⁻ z, ∫⁻ y, F (addBulk p (putLength L (coefficients β L,z),y))
        ∂(gaussianLaw B.e).toMeasure ∂ν.toMeasure := by
  have hm : Measurable (fun z => F (addBulk p z)) := hf.comp (addBulk_meas p)
  rw [fullAt,lintegral_map hf (addBulk_meas p),lintegral_prod _ hm.aemeasurable,
    atLength_eval,lintegral_map hm.lintegral_prod_right' (put_meas β L)]

/-- The full marked integral in image Haar coordinates. -/
theorem full_product (t : Triple) (B A : SmoothBasis) (β C d : ℝ)
    (ν : ProbabilityMeasure Chart) {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    {J : H0 → Perimeter} (hJ : Measurable J)
    (he : leftLaw t b hJ = (records t C d ν).map (chartRecord t β))
    {F : State → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ w, markTest t F (fullPair B J w) ∂diskLaw B p b) =
      ∫⁻ L, ∫⁻ g, ∫⁻ x, F (reembed t g x) ∂fullAt A p β L ν
        ∂imageHaar t ∂perimeterLaw C d := by
  have hm := bulkTest_meas B p hf
  rw [full_left t B hp hb hJ hf,he,lintegral_map hm (record_meas t β),
    chartRecord_integral t β C d ν hm]
  apply lintegral_congr
  intro L
  apply lintegral_congr
  intro g
  rw [fullAt,← move_bulk t g B A p _ hf,atLength_eval]
  exact (lintegral_map (show Measurable (fun x => bulkTest B p F (reembed t g x)) from
    hm.comp (reembed_meas t g)) (put_meas β L)).symm

/-- Joint marked identity at all positive bulk charges with one constant.
The unit law supplied here is the harmonic part in the selected chart. -/
def MarkedFormula (t : Triple) (β C : ℝ) (ν : ProbabilityMeasure Chart)
    (J : H0 → Perimeter) : Prop :=
  ∀ (B A : SmoothBasis) (p : ℝ), 0 < p → ∀ F : State → ℝ≥0∞, Measurable F →
    (∫⁻ w, markTest t F (fullPair B J w) ∂diskLaw B p (boundaryCharge β)) =
      ∫⁻ L, ∫⁻ g, ∫⁻ x, F (reembed t g x) ∂fullAt A p β L ν
        ∂imageHaar t ∂perimeterLaw C (1 + 2 * boundaryCharge β / β)

/-- The test on the full local field and its whole boundary measure. -/
def JointFormula (t : Triple) (β C : ℝ) (ν : ProbabilityMeasure Chart)
    (J : H0 → Perimeter) : Prop :=
  ∀ (B A : SmoothBasis) (p : ℝ), 0 < p → ∀ F : Pair → ℝ≥0∞, Measurable F →
    (∫⁻ w, F (fullPair B J w) ∂diskLaw B p (boundaryCharge β)) =
      ∫⁻ L, ∫⁻ g, ∫⁻ x, F (weyl t (x.1,g),push g t x.2) ∂fullAt A p β L ν
        ∂imageHaar t ∂perimeterLaw C (1 + 2 * boundaryCharge β / β)

theorem forget_marks {t : Triple} {β C : ℝ} {ν : ProbabilityMeasure Chart}
    {J : H0 → Perimeter} (h : MarkedFormula t β C ν J) : JointFormula t β C ν J := by
  intro B A p hp F hf
  have he : markTest t (F ∘ Prod.fst) = F := by
    funext x
    simp [markTest]
  have hh := h B A p hp _ (hf.comp measurable_fst)
  rw [he] at hh
  exact hh

theorem subcritical_full (t : Triple) {β : ℝ} (hb : 0 < β)
    {ν : ProbabilityMeasure Chart} (hd : ∀ᵐ z ∂ν.toMeasure, NoAtoms z.2.toMeasure)
    {J : H0 → Perimeter} (hJ : Measurable J) {C : ℝ}
    (he : Unmarked t (fieldView (weyl t)) (disksAt β ν)
      (((constantLaw (boundaryCharge β)).prod (source (boundaryCharge β))).map
        (readPair J)) C (2 + 4/β^2)) :
    MarkedFormula t β C (representative t (weyl_meas t) β ν) J := by
  intro B A p hp F hf
  rw [perimeter_exponent hb (show boundaryCharge β = 2 / β + β / 2 from rfl)]
  exact full_product t B A β C _ _ hp (charge_positive hb) hJ (subcritical_product t hb hd hJ he) hf

theorem critical_full (t : Triple) {ν : ProbabilityMeasure Chart} {a : ℝ}
    {K : H0 → Perimeter} (hK : Measurable K)
    (he : leftLaw t 2 hK = criticalMixture t (weyl_meas t) ν a) :
    MarkedFormula t 2 a ν K := by
  intro B A p hp F hf
  rw [critical_product] at he
  rw [show boundaryCharge 2 = 2 by norm_num [boundaryCharge],
    show (1 + 2 * (2:ℝ) / 2) = 3 by norm_num]
  exact full_product t B A 2 a 3 ν hp (by norm_num : (0:ℝ) < 2) hK he hf

/-- Both sides of the critical limit with the Gaussian present. This still
requires the unmarked harmonic input and the two underlying limit laws. -/
theorem full_limit (B₀ : SmoothBasis) (t : Triple)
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
    (he : ∀ i, Unmarked t (fieldView (weyl t)) (disksAt (β i) (ρ i))
      (((constantLaw (boundaryCharge (β i))).prod (source (boundaryCharge (β i)))).map
        (readPair (J i))) (C i) (2 + 4/(β i)^2)) :
    ∃ (ν : ProbabilityMeasure Chart) (a : ℝ), 0 < a ∧
      μ = combined B₀ localCode ν ∧ (∀ᵐ z ∂ν.toMeasure, LocalHarmonic z.1) ∧
      Tendsto (fun i => C i * (criticalScale (β i) : ℝ) ^
        (2 * boundaryCharge (β i) / β i)) atTop (𝓝 a) ∧
      leftLaw t 2 hK = criticalMixture t (weyl_meas t) ν a ∧
      MarkedFormula t 2 a ν K ∧ JointFormula t 2 a ν K := by
  obtain ⟨ν,a,ha',heq,hν,ht,hm,_⟩ := from_unit_weyl B₀ t hb hsub hβ hJ hK hj hk h ha
    hd hh hl C hC he
  have hfull := critical_full t hK hm
  exact ⟨ν,a,ha',heq,hν,ht,hm,hfull,forget_marks hfull⟩

end DiskDet.TripleAction

end
end
