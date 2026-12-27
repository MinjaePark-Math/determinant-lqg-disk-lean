import DiskDet.PalmGraph

/-! ## PalmLengths -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass
set_option maxHeartbeats 480000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local instance bCountPalmGraph : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology


open MobiusChart PerimeterDraw CriticalLocalization
local instance probLengths : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
/-! Transfer the graph statement to image Haar, and to every constant mode
over each of the resulting typical triples. -/

theorem haar_ac (t : Triple) : imageHaar t ≪ sorted t := by
  obtain ⟨k,hk,_,he⟩ := proportional t t
  intro s hs
  have h : weighted t s = 0 := withDensity_absolutelyContinuous _ _ hs
  rw [he,Measure.smul_apply,smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hk

theorem swap_push (a : ℝ) (w : Points) (p : R) :
    labelledPush a (swap w) p = labelledPush a w p := by
  apply Prod.ext
  · funext i
    simp only [labelledPush,swap,triplePush,push,addRoot]
    ring
  · simp only [labelledPush,swap,product_density,product,mul_comm (pair a w.2.2 _)
      (pair a w.2.1 _)]

theorem sorted_push (t : Triple) {w : Points} (hw : distinct w) (a : ℝ) (p : R) :
    labelledPush a (marks (cyclic t w)) p = labelledPush a w p := by
  rcases cyclic_cases t hw with h|h
  · exact congrArg (fun v => labelledPush a v p) h.symm
  conv_rhs => rw [h]
  exact (swap_push a _ _).symm

variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

theorem haar_recovery (t : Triple) : ∀ᵐ g ∂imageHaar t, ∀ᵐ x ∂Pstd,
    (insertedAt ha hb g x).2 = lengthOf ha hb (insertedAt ha hb g x).1 := by
  let H := fun w => ∫⁻ x, failure ha hb (labelledPush a w (record ha hb x)) ∂Pstd
  have hm : Measurable H :=
    ((failure_meas ha hb).comp (push_joint ha hb)).lintegral_prod_right'
  have he : ∀ᵐ g ∂sorted t, H (marks g) = 0 := by
    apply (ae_map_iff (cyclic_meas t).aemeasurable
      (show MeasurableSet {g | H (marks g) = 0} from
        (hm.comp marks_cont.measurable) (measurableSet_singleton 0))).mpr
    filter_upwards [positions_good,inserted_recovery ha hb] with w hw h
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [h] with x hx
    rw [sorted_push t hw]
    exact (failure_zero ha hb _).mpr hx
  filter_upwards [(haar_ac t).ae_le he] with g hg
  have hf : Measurable (fun x => failure ha hb (insertedAt ha hb g x)) :=
    (failure_meas ha hb).comp (insertedAt_meas ha hb g)
  filter_upwards [(lintegral_eq_zero_iff hf).mp hg] with x hx using (failure_zero ha hb _).mp hx

theorem haar_shift (t : Triple) : ∀ᵐ g ∂imageHaar t, ∀ᵐ x ∂Pstd, ∀ c : ℝ,
    lengthOf ha hb (readings a g rays (x,c)) =
      stretch a c • (insertedAt ha hb g x).2 := by
  filter_upwards [haar_recovery ha hb t] with g hg
  filter_upwards [hg] with x hx c
  rw [readings_at ha hb,hx]
  exact lengthOf_add ha hb _ c

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSingle -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass
set_option maxHeartbeats 480000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local instance bCountPalmLengths : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology


open MobiusChart HarmonicKernel ModeChange FullField
/-! A single root with arbitrary interior probes and the unscaled zero mode. -/
local instance probSingle : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

def probes (z : ℕ → ℂ) (hz : ∀ i, ‖z i‖ < 1) : Probes where
  z i _ := z i
  cont _ := continuous_const
  inside i _ := hz i

def singular (a : ℝ) (z : ℕ → ℂ) (w : B) (i : ℕ) := -a * Real.log ‖z i - w.val‖
def oneSeq (a : ℝ) (z : ℕ → ℂ) (w : B) (p : Ω × ℝ) (i : ℕ) :=
  plain z p i + singular a z w i

theorem singular_meas (a : ℝ) (z : ℕ → ℂ) : Measurable (singular a z) := by
  unfold singular
  fun_prop

theorem oneSeq_meas (a : ℝ) (z : ℕ → ℂ) :
    Measurable (fun p : B × Ω × ℝ => oneSeq a z p.1 p.2) :=
  ((plain_measurable z).comp measurable_snd).add ((singular_meas a z).comp measurable_fst)

variable {a : ℝ} (ha : 0 < a) (hb : a < 2)
def shiftedMass (p : Ω × ℝ) := stretch a p.2 • (record ha hb p.1).2

theorem shiftedMass_meas : Measurable (shiftedMass ha hb) :=
  measurable_snd.comp ((move_meas a).comp
    (((record_meas ha hb).comp measurable_fst).prodMk measurable_snd))

instance shifted_finite (p : Ω × ℝ) : IsFiniteMeasure (shiftedMass ha hb p) := by
  constructor
  change (stretch a p.2 • (sub_limit ha hb p.1 : Measure B)) univ < ∞
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem root_integral_at (z : ℕ → ℂ) (hz : ∀ i, ‖z i‖ < 1) (c : ℝ)
    {F : B × Ω → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, ∫⁻ w, F (w,plain z (x,c)) ∂(sub_limit ha hb x : Measure B) ∂Pstd) =
      ∫⁻ w, ∫⁻ x, F (w,oneSeq a z w (x,c)) ∂Pstd ∂mCircle := by
  let T := probes z hz
  let G := fun p : B × Ω => F (p.1,fun i => p.2 i + c + singular a z p.1 i)
  have hg : Measurable G := hf.comp (measurable_fst.prodMk
    (measurable_pi_lambda _ fun i =>
      (((measurable_pi_apply i).comp measurable_snd).add measurable_const).add
      (((measurable_pi_apply i).comp (singular_meas a z)).comp measurable_fst)))
  refine Eq.trans ?_ (T.rooted_integral ha hb hg)
  refine lintegral_congr fun x => lintegral_congr fun w => ?_
  apply congrArg F
  refine Prod.ext rfl ?_
  funext i
  change obs (z i) x + c = obs (z i) x - a/2 * K (z i) (ray 1 w) + c + singular a z w i
  rw [boundary_K,singular]
  ring

def rootCharge (a : ℝ) := boundaryCharge a - a/2

theorem mode_swap (q : ℝ) {F : Ω × ℝ → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ p, F p ∂source q) =
      ∫⁻ c : ℝ, ENNReal.ofReal (Real.exp (-q*c)) * ∫⁻ x, F (x,c) ∂Pstd := by
  rw [source,lintegral_prod_symm _ hf.aemeasurable,constantMeasure]
  exact lintegral_withDensity_eq_lintegral_mul _ (show Measurable
    (fun c : ℝ => ENNReal.ofReal (Real.exp (-q*c))) by fun_prop) hf.lintegral_prod_left'

theorem shifted_test_meas (z : ℕ → ℂ) {F : B × Ω → ℝ≥0∞} (hf : Measurable F) :
    Measurable (fun p => ∫⁻ w, F (w,plain z p) ∂shiftedMass ha hb p) := by
  have hg : Measurable (fun p : (Ω × ℝ) × B => F (p.2,plain z p.1)) :=
    hf.comp (measurable_snd.prodMk ((plain_measurable z).comp measurable_fst))
  have hm := integrate_meas (shiftedMass_meas ha hb) hg
  simp only [finPart_eq] at hm
  exact hm

theorem rooted_cost (a c : ℝ) :
    ENNReal.ofReal (Real.exp (-boundaryCharge a*c)) * stretch a c =
    ENNReal.ofReal (Real.exp (-rootCharge a*c)) := by
  rw [stretch,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,rootCharge]
  congr 2
  ring

theorem one_mode (z : ℕ → ℂ) (hz : ∀ i, ‖z i‖ < 1)
    {F : B × Ω → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ p, ∫⁻ w, F (w,plain z p) ∂shiftedMass ha hb p ∂source (boundaryCharge a)) =
      ∫⁻ w, ∫⁻ p, F (w,oneSeq a z w p) ∂source (rootCharge a) ∂mCircle := by
  have hm : Measurable (fun y : B × Ω × ℝ => F (y.1,oneSeq a z y.1 y.2)) :=
    hf.comp (measurable_fst.prodMk (oneSeq_meas a z))
  have hm' : Measurable (fun y : (Ω × ℝ) × B => F (y.2,oneSeq a z y.2 y.1)) :=
    hm.comp measurable_swap
  haveI : SigmaFinite (source (rootCharge a)) := by unfold source; infer_instance
  refine Eq.trans ?_ (lintegral_lintegral_swap (μ := source (rootCharge a)) (ν := mCircle)
    (f := fun p w => F (w,oneSeq a z w p)) hm'.aemeasurable)
  have h' : Measurable (fun p => ∫⁻ w, F (w,oneSeq a z w p) ∂mCircle) := hm'.lintegral_prod_right'
  rw [mode_swap _ (shifted_test_meas ha hb z hf),mode_swap _ h']
  refine lintegral_congr fun c => ?_
  simp only [shiftedMass,lintegral_smul_measure,smul_eq_mul]
  rw [lintegral_const_mul' _ _ (show stretch a c ≠ ∞ from ENNReal.ofReal_ne_top),
    ← mul_assoc,rooted_cost]
  have hmc : Measurable (fun p : B × Ω => F (p.1,oneSeq a z p.1 (p.2,c))) :=
    hm.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  refine congrArg (_ * ·) ?_
  refine Eq.trans (root_integral_at ha hb z hz c hf) ?_
  exact lintegral_lintegral_swap hmc.aemeasurable

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSingleTransport -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass
set_option maxHeartbeats 480000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local instance bCountPalmSingle : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology


open MobiusChart ModeChange
/-! One boundary insertion, transported at effective charge 2/a. -/

def movedProbe (t g : Triple) (z : ℕ → ℂ) := MobiusChart.normalize t g ∘ z
def plus (t g : Triple) (a : ℝ) (z : ℕ → ℂ) (u : Ω) (i : ℕ) :=
  u i + boundaryCharge a * logTerm t g (z i)
def rootOffset (t g : Triple) (a : ℝ) (w : B) := -(a/2)*logTerm t g w.val

theorem plus_meas (t g : Triple) (a : ℝ) (z : ℕ → ℂ) :
    Measurable (plus t g a z) :=
  measurable_pi_lambda _ fun _ => (measurable_pi_apply _).add measurable_const

theorem root_move (t g : Triple) (a : ℝ) {z : ℕ → ℂ} (hz : ∀ i, ‖z i‖ < 1)
    (w : B) (p : Ω × ℝ) (i : ℕ) :
    plus t g a z (oneSeq a (movedProbe t g z) (edge t g w) p) i =
      pulled t g (rootCharge a) z (p.1,p.2 + rootOffset t g a w) i + singular a z w i := by
  have hn : z i ≠ w.val := fun h => (hz i).ne ((congrArg norm h).trans w.property)
  simp only [plus,oneSeq,plain,singular,movedProbe,Function.comp_apply,edge,pulled,
    rootCharge,rootOffset]
  rw [log_chord t g (hz i).le w.property.le hn]
  ring

theorem one_transport (t g : Triple) (a : ℝ) {z : ℕ → ℂ} (hz : ∀ i, ‖z i‖ < 1)
    (h0 : z 0 = 0) (w : B) :
    (source (rootCharge a)).map (fun p =>
      plus t g a z (oneSeq a (movedProbe t g z) (edge t g w) p)) =
    ENNReal.ofReal (Real.exp (rootCharge a * rootOffset t g a w)) •
      (source (rootCharge a)).map (oneSeq a z w) := by
  let U := fun u : Ω => fun i => u i + singular a z w i
  have hu : Measurable U := measurable_pi_lambda _ fun _ =>
    (measurable_pi_apply _).add measurable_const
  have he : (fun p => plus t g a z (oneSeq a (movedProbe t g z) (edge t g w) p)) =
      (U ∘ pulled t g (rootCharge a) z) ∘
      (fun p : Ω × ℝ => (p.1,p.2 + rootOffset t g a w)) :=
    funext fun p => funext (root_move t g a hz w p)
  have hm := pulled_measurable t g (rootCharge a) z
  rw [he,← Measure.map_map (hu.comp hm) (by fun_prop),translated_source,Measure.map_smul,
    ← Measure.map_map hu hm,countable_cov t g _ z hz h0,Measure.map_map hu (plain_measurable z)]
  rfl

theorem one_jac (t g : Triple) {a : ℝ} (ha : 0 < a) (w : B) :
    jac t g w * ENNReal.ofReal (Real.exp (rootCharge a * rootOffset t g a w)) = 1 := by
  rw [jac_exp,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,
    show logTerm t g w.val + rootCharge a * rootOffset t g a w = 0 by
      unfold rootCharge rootOffset boundaryCharge
      field_simp
      ring,Real.exp_zero,ENNReal.ofReal_one]

theorem one_map_meas (a : ℝ) (z : ℕ → ℂ) (w : B) : Measurable (oneSeq a z w) :=
  (plain_measurable z).add measurable_const

theorem one_test (t g : Triple) {a : ℝ} (ha : 0 < a) {z : ℕ → ℂ} (hz : ∀ i, ‖z i‖ < 1)
    (h0 : z 0 = 0) (w : B) {F : Ω → ℝ≥0∞} (hf : Measurable F) :
    jac t g w * (∫⁻ p, F (plus t g a z (oneSeq a (movedProbe t g z) (edge t g w) p))
      ∂source (rootCharge a)) =
      ∫⁻ p, F (oneSeq a z w p) ∂source (rootCharge a) := by
  have hm : Measurable (fun p => plus t g a z (oneSeq a (movedProbe t g z) (edge t g w) p)) :=
    (plus_meas t g a z).comp (one_map_meas _ _ _)
  rw [← lintegral_map hf hm,one_transport t g a hz h0 w,lintegral_smul_measure,smul_eq_mul,
    ← mul_assoc,one_jac t g ha,one_mul,lintegral_map hf (one_map_meas _ _ _)]

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmWeylLaw -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass
set_option maxHeartbeats 480000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local instance bCountPalmSingleTransport : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology


open MobiusChart ModeChange FullField
local instance probWeyl : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

/-! Covariance of the one-mark Campbell measure. The test sees arbitrary
countably many interior evaluations of the field and a point of the circle. -/
theorem campbell (t g : Triple) {z : ℕ → ℂ} (hz : ∀ i, ‖z i‖ < 1) (h0 : z 0 = 0)
    {F : B × Ω → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ p, ∫⁻ w, F (edge g t w,pulled t g (boundaryCharge a) z p)
        ∂shiftedMass ha hb p ∂source (boundaryCharge a)) =
    ∫⁻ p, ∫⁻ w, F (w,plain z p) ∂shiftedMass ha hb p ∂source (boundaryCharge a) := by
  let G := fun p : B × Ω => F (edge g t p.1,plus t g a z p.2)
  have hg : Measurable G := hf.comp
    (((edge_meas g t).comp measurable_fst).prodMk ((plus_meas t g a z).comp measurable_snd))
  let y := movedProbe t g z
  have hy (i) : ‖y i‖ < 1 := normalize_interior t g (hz i)
  haveI : SigmaFinite (source (rootCharge a)) := by unfold source; infer_instance
  have hm : Measurable (fun w => ∫⁻ p, G (w,oneSeq a y w p) ∂source (rootCharge a)) :=
    (hg.comp (measurable_fst.prodMk (oneSeq_meas a y))).lintegral_prod_right'
  refine (one_mode ha hb y hy hg).trans ?_
  rw [one_mode ha hb z hz hf,circle_change t g hm]
  refine lintegral_congr fun w => ?_
  have hf' : Measurable (fun v => F (w,v)) := hf.comp measurable_prodMk_left
  simp only [G,undo]
  exact one_test t g ha hz h0 w hf'

theorem campbell_decoded (t g : Triple) {F : B × Ω → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ p, ∫⁻ w, F (edge g t w,pulled t g (boundaryCharge a) rays p)
        ∂shiftedMass ha hb p ∂source (boundaryCharge a)) =
    ∫⁻ p, ∫⁻ w, F (w,pulled t g (boundaryCharge a) rays p)
      ∂lengthOf ha hb (pulled t g (boundaryCharge a) rays p) ∂source (boundaryCharge a) := by
  let H := fun v => ∫⁻ w, F (w,v) ∂lengthOf ha hb v
  have hm : Measurable H := by
    have hh : Measurable (fun p : Ω × B => F (p.2,p.1)) := hf.comp measurable_swap
    have h := integrate_meas (lengthOf_meas ha hb) hh
    haveI (v : Ω) := finite_decoded ha hb v
    simp only [finPart_eq] at h
    exact h
  have h := congrArg (fun μ : Measure Ω => ∫⁻ v, H v ∂μ)
    (countable_cov t g (boundaryCharge a) rays rays_lt rays_zero)
  dsimp only at h
  rw [lintegral_map hm (pulled_measurable _ _ _ _),lintegral_map hm (plain_measurable _)] at h
  refine (campbell ha hb t g rays_lt rays_zero hf).trans (Eq.trans ?_ h.symm)
  apply lintegral_congr_ae
  unfold source
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (lengthOf_exact ha hb)] with p hp
  have he : lengthOf ha hb (plain rays p) = shiftedMass ha hb p := hp p.2
  unfold H
  rw [he]

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmKernel -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass
set_option maxHeartbeats 480000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local instance bCountPalmWeylLaw : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology


open MobiusChart ModeChange FullField RadialMeasure
local instance probKernel : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

theorem plain_sigma (q : ℝ) (z : ℕ → ℂ) (h0 : z 0 = 0) :
    SigmaFinite ((source q).map (plain z)) := by
  refine ⟨⟨⟨fun n : ℕ => {x | |x 0| ≤ n},fun _ => trivial,?_,?_⟩⟩⟩
  · intro n
    rw [Measure.map_apply (plain_measurable z)
      (measurableSet_le (measurable_pi_apply 0).abs measurable_const),source]
    have e : plain z ⁻¹' {x | |x 0| ≤ n} =ᵐ[(Pstd).prod (constantMeasure q)]
        (univ : Set Ω) ×ˢ Icc (-(n:ℝ)) n := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae regular_ae] with p h
      change (|plain z p 0| ≤ n) = (p ∈ (univ : Set Ω) ×ˢ Icc (-(n:ℝ)) n)
      simp [plain,h0,obs_eq h (show ‖(0:ℂ)‖ < 1 by simp),field_zero,abs_le]
    rw [measure_congr e,Measure.prod_prod,measure_univ,one_mul,constantMeasure,
      withDensity_apply _ measurableSet_Icc]
    have hi : IntegrableOn (fun c : ℝ => Real.exp (-q*c)) (Icc (-(n:ℝ)) n) :=
      (show Continuous (fun c : ℝ => Real.exp (-q*c)) by fun_prop).integrableOn_Icc
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ =>
      (Real.exp_pos _).le)).mp hi.hasFiniteIntegral
  apply eq_univ_of_forall
  intro x
  obtain ⟨n,h⟩ := exists_nat_ge |x 0|
  exact mem_iUnion.mpr ⟨n,h⟩

variable {μ : Measure Ω} [SigmaFinite μ] {U V : Ω → Measure B}

theorem equal_on_events (hu : Measurable U) (hv : Measurable V)
    (he : ∀ F : B × Ω → ℝ≥0∞, Measurable F →
      (∫⁻ v, ∫⁻ w, F (w,v) ∂U v ∂μ) = ∫⁻ v, ∫⁻ w, F (w,v) ∂V v ∂μ)
    {s : Set B} (hs : MeasurableSet s) :
    ∀ᵐ v ∂μ, U v s = V v s := by
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
    ((Measure.measurable_coe hs).comp hu) ((Measure.measurable_coe hs).comp hv) ?_
  intro A hA _
  let F := fun p : B × Ω => A.indicator (1 : Ω → ℝ≥0∞) p.2 *
    s.indicator (1 : B → ℝ≥0∞) p.1
  have hf : Measurable F := ((show Measurable (1 : Ω → ℝ≥0∞) from measurable_const).indicator hA
    |>.comp measurable_snd).mul (((show Measurable (1 : B → ℝ≥0∞) from measurable_const).indicator hs).comp measurable_fst)
  have h (ν : Ω → Measure B) :
      (∫⁻ v, ∫⁻ w, F (w,v) ∂ν v ∂μ) = ∫⁻ v in A, ν v s ∂μ := by
    rw [← lintegral_indicator hA]
    refine lintegral_congr fun v => ?_
    by_cases h : v ∈ A
    · simp only [F,indicator_of_mem h,Pi.one_apply,one_mul,lintegral_indicator_one hs]
    · simp [F,h]
  exact (h U).symm.trans ((he F hf).trans (h V))

open MeasurableSpace in
theorem equal_kernels (hu : Measurable U) (hv : Measurable V) (hfin : ∀ v, IsFiniteMeasure (U v))
    (he : ∀ F : B × Ω → ℝ≥0∞, Measurable F →
      (∫⁻ v, ∫⁻ w, F (w,v) ∂U v ∂μ) = ∫⁻ v, ∫⁻ w, F (w,v) ∂V v ∂μ) :
    U =ᵐ[μ] V := by
  let C := generateSetAlgebra (countableGeneratingSet B)
  have hC : IsSetAlgebra C := isSetAlgebra_generateSetAlgebra
  have hc : C.Countable := countable_generateSetAlgebra countable_countableGeneratingSet
  have hg : generateFrom C = (inferInstance : MeasurableSpace B) := by
    unfold C
    rw [generateFrom_generateSetAlgebra_eq, generateFrom_countableGeneratingSet]
  have hpi : IsPiSystem C := fun _ h₁ _ h₂ _ => hC.inter_mem h₁ h₂
  have hn : ∀ᵐ v ∂μ, ∀ s ∈ C, U v s = V v s := by
    refine (ae_ball_iff hc).mpr ?_
    intro s hs
    have hm : MeasurableSet[generateFrom C] s := measurableSet_generateFrom hs
    rw [hg] at hm
    exact equal_on_events hu hv he hm
  filter_upwards [hn] with v h
  haveI := hfin v
  exact Measure.ext_of_generateFrom_of_iUnion C (fun _ => Set.univ)
    hg.symm hpi (Set.iUnion_const Set.univ) (fun _ => hC.univ_mem)
    (fun _ => measure_ne_top _ _) h

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmConformal -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass
set_option maxHeartbeats 480000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local instance bCountPalmKernel : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology


open MobiusChart ModeChange FullField
local instance probConf : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
/-! Read both the old and the new probes from one countable family. -/
def both (t g : Triple) (i : ℕ) :=
  if i % 2 = 0 then rays (i/2) else MobiusChart.normalize g t (rays (i/2))

theorem both_lt (t g : Triple) (i : ℕ) : ‖both t g i‖ < 1 := by
  unfold both
  split
  · exact rays_lt _
  exact normalize_interior g t (rays_lt _)

theorem both_zero (t g : Triple) : both t g 0 = 0 := by simp [both,rays_zero]

def evenRead (v : Ω) (i : ℕ) := v (2*i)
def oldRead (t g : Triple) (q : ℝ) (v : Ω) (i : ℕ) :=
  v (2*i+1) - q * logTerm t g (MobiusChart.normalize g t (rays i))

theorem even_meas : Measurable evenRead := measurable_pi_lambda _ fun _ => measurable_pi_apply _
theorem old_meas (t g : Triple) (q : ℝ) : Measurable (oldRead t g q) :=
  measurable_pi_lambda _ fun _ => (measurable_pi_apply _).sub measurable_const

theorem even_plain (t g : Triple) (p : Ω × ℝ) :
    evenRead (plain (both t g) p) = plain rays p := by
  funext i
  have h : both t g (2*i) = rays i := by simp [both]
  rw [evenRead,plain,h,plain]

theorem even_pulled (t g : Triple) (q : ℝ) (p : Ω × ℝ) :
    evenRead (pulled t g q (both t g) p) = pulled t g q rays p := by
  funext i
  have h : both t g (2*i) = rays i := by simp [both]
  rw [evenRead,pulled,h,pulled]

theorem old_pulled (t g : Triple) (q : ℝ) (p : Ω × ℝ) :
    oldRead t g q (pulled t g q (both t g) p) = plain rays p := by
  funext i
  have h : both t g (2*i+1) = MobiusChart.normalize g t (rays i) := by
    rw [both,if_neg (by omega),show (2*i+1)/2 = i by omega]
  rw [oldRead,pulled,h,add_sub_cancel_right,normalize_inverse g t (rays_lt i).le,plain]

variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

def newLength (v : Ω) := lengthOf ha hb (evenRead v)
def oldLength (t g : Triple) (v : Ω) :=
  (lengthOf ha hb (oldRead t g (boundaryCharge a) v)).map (edge g t)

theorem new_meas : Measurable (newLength ha hb) := (lengthOf_meas ha hb).comp even_meas

theorem oldLength_meas (t g : Triple) : Measurable (oldLength ha hb t g) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [oldLength,Measure.map_apply (edge_meas g t) hs]
  exact (Measure.measurable_coe ((edge_meas g t) hs)).comp
    ((lengthOf_meas ha hb).comp (old_meas _ _ _))

theorem mass_plain (q : ℝ) :
    ∀ᵐ p ∂source q, lengthOf ha hb (plain rays p) = shiftedMass ha hb p := by
  unfold source
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (lengthOf_exact ha hb)] with p hp
  exact hp p.2

theorem new_finite (v : Ω) : IsFiniteMeasure (newLength ha hb v) :=
  finite_decoded ha hb _

theorem old_finite (t g : Triple) (v : Ω) : IsFiniteMeasure (oldLength ha hb t g v) := by
  haveI := finite_decoded ha hb (oldRead t g (boundaryCharge a) v)
  unfold oldLength
  infer_instance

theorem joint_eval {U : Ω → Measure B} (hu : Measurable U) (hfin : ∀ v, IsFiniteMeasure (U v))
    {F : B × Ω → ℝ≥0∞} (hf : Measurable F) :
    Measurable (fun v => ∫⁻ w, F (w,v) ∂U v) := by
  have hh : Measurable (fun p : Ω × B => F (p.2,p.1)) := hf.comp measurable_swap
  have h := integrate_meas hu hh
  simp only [finPart_eq] at h
  exact h

theorem recover_mapped (t g : Triple) :
    ∀ᵐ p ∂source (boundaryCharge a),
      lengthOf ha hb (pulled t g (boundaryCharge a) rays p) =
      (shiftedMass ha hb p).map (edge g t) := by
  let q := boundaryCharge a
  let z := both t g
  let μ := (source q).map (plain z)
  let f := pulled t g q z
  have hf : Measurable f := pulled_measurable _ _ _ _
  have he : (source q).map f = μ := countable_cov t g q z (both_lt t g) (both_zero t g)
  haveI : SigmaFinite μ := plain_sigma q z (both_zero t g)
  have hk : newLength ha hb =ᵐ[μ] oldLength ha hb t g := by
    apply equal_kernels (new_meas ha hb) (oldLength_meas ha hb t g) (new_finite ha hb)
    intro F hF
    have hn := joint_eval (new_meas ha hb) (new_finite ha hb) hF
    have ho := joint_eval (oldLength_meas ha hb t g) (old_finite ha hb t g) hF
    conv_lhs => unfold μ
    conv_rhs => rw [← he]
    rw [lintegral_map hn (plain_measurable z),lintegral_map ho hf]
    refine Eq.trans ?_ ((campbell ha hb t g (both_lt t g) (both_zero t g) hF).symm.trans ?_)
    · apply lintegral_congr_ae
      filter_upwards [mass_plain ha hb q] with p hp
      rw [newLength,show evenRead (plain z p) = plain rays p from even_plain t g p,hp]
    · apply lintegral_congr_ae
      filter_upwards [mass_plain ha hb q] with p hp
      have hw : Measurable (fun w => F (w,f p)) := hF.comp measurable_prodMk_right
      rw [oldLength,show oldRead t g (boundaryCharge a) (f p) = plain rays p from old_pulled t g q p,
        hp,lintegral_map hw (edge_meas g t)]
  rw [← he] at hk
  filter_upwards [ae_of_ae_map hf.aemeasurable hk,mass_plain ha hb q] with p hp hL
  change newLength ha hb (pulled t g q (both t g) p) =
    oldLength ha hb t g (pulled t g q (both t g) p) at hp
  unfold newLength oldLength at hp
  rw [even_pulled,old_pulled t g q p,hL] at hp
  exact hp

theorem mode_ne (q : ℝ) : NeZero (constantMeasure q) := by
  constructor
  intro h
  have hf : Measurable (fun c : ℝ => ENNReal.ofReal (Real.exp (-q*c))) := by fun_prop
  obtain ⟨c,hc⟩ := ((withDensity_eq_zero_iff hf.aemeasurable).mp h).exists
  exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hc

theorem covariance_all_constants (t g : Triple) :
    ∀ᵐ x ∂Pstd, ∀ c : ℝ, lengthOf ha hb (pulled t g (boundaryCharge a) rays (x,c)) =
      stretch a c • ((sub_limit ha hb x : Measure B).map (edge g t)) := by
  haveI := mode_ne (boundaryCharge a)
  have hp := recover_mapped ha hb t g
  unfold source at hp
  filter_upwards [Measure.ae_ae_of_ae_prod hp] with x hx c
  obtain ⟨b,hb'⟩ := hx.exists
  have he : pulled t g (boundaryCharge a) rays (x,c) =
      fun i => pulled t g (boundaryCharge a) rays (x,b) i + (c-b) := by
    funext i
    simp only [pulled]
    ring
  have hm : shiftedMass ha hb (x,b) = stretch a b • (sub_limit ha hb x : Measure B) := rfl
  have hs : stretch a (c-b) * stretch a b = stretch a c := by
    rw [stretch,stretch,stretch,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,
      ← mul_add,sub_add_cancel]
  rw [he,lengthOf_add,hb',hm,Measure.map_smul,smul_smul,hs]

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmMarkedTransport -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass
set_option maxHeartbeats 480000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local instance bCountPalmConformal : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology


open MobiusChart ModeChange CriticalLocalization
local instance probMarkedTransport : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
/-! Pull the singular factor out of the decoded measure at a Haar-typical
triple, after applying the appropriate effective-charge change of chart. -/
def insertWeight (a : ℝ) (g : Triple) (v : B) :=
  ENNReal.ofReal (product a (marks g).1 (marks g).2.1 (marks g).2.2 v)

theorem weight_meas (a : ℝ) (g : Triple) : Measurable (insertWeight a g) :=
  (product_meas a _ _ _).ennreal_ofReal

variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

def insertedGraph (g : Triple) := {v : Ω |
  (lengthOf ha hb v).withDensity (insertWeight a g) =
    lengthOf ha hb (insertSeq a g rays v)}

theorem insertedGraph_meas (g : Triple) : MeasurableSet (insertedGraph ha hb g) := by
  have hm : Measurable (fun v => (lengthOf ha hb v).withDensity (insertWeight a g)) := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp_rw [withDensity_apply _ hs,← lintegral_indicator hs]
    exact (Measure.measurable_lintegral ((weight_meas a g).indicator hs)).comp (lengthOf_meas ha hb)
  exact ((insertSeq_meas a g rays).prodMk hm) (graph_meas ha hb)

theorem insertedGraph_plain (t : Triple) (q : ℝ) :
    ∀ᵐ g ∂imageHaar t, ∀ᵐ p ∂source q, plain rays p ∈ insertedGraph ha hb g := by
  filter_upwards [haar_shift ha hb t] with g hg
  have hs : ∀ᵐ p ∂source q, ∀ c : ℝ,
      lengthOf ha hb (readings a g rays (p.1,c)) =
      stretch a c • (insertedAt ha hb g p.1).2 :=
    Measure.quasiMeasurePreserving_fst.ae hg
  filter_upwards [hs,mass_plain ha hb q] with p hp hm
  change (lengthOf ha hb (plain rays p)).withDensity (insertWeight a g) =
    lengthOf ha hb (readings a g rays (p.1,p.2))
  rw [hm,hp p.2,insertedAt,product_density,shiftedMass,withDensity_smul_measure]
  rfl

theorem insertedGraph_pulled (t : Triple) :
    ∀ᵐ g ∂imageHaar t, ∀ᵐ p ∂source (charge a),
      pulled g target (charge a) rays p ∈ insertedGraph ha hb g := by
  filter_upwards [insertedGraph_plain ha hb t (charge a)] with g hg
  have hm := insertedGraph_meas ha hb g
  apply (ae_map_iff (pulled_measurable g target (charge a) rays).aemeasurable hm).mp
  rw [countable_cov g target _ rays rays_lt rays_zero]
  exact (ae_map_iff (plain_measurable rays).aemeasurable hm).mpr hg

theorem insertedGraph_shift {g : Triple} {v : Ω} (hv : v ∈ insertedGraph ha hb g) (c : ℝ) :
    (fun i => v i + c) ∈ insertedGraph ha hb g := by
  have he : insertSeq a g rays (fun i => v i + c) =
      fun i => insertSeq a g rays v i + c := by funext i; unfold insertSeq; ring
  change (lengthOf ha hb v).withDensity (insertWeight a g) =
    lengthOf ha hb (insertSeq a g rays v) at hv
  simp only [insertedGraph,mem_setOf_eq,he,lengthOf_add,withDensity_smul_measure,hv]

theorem marked_transport (t : Triple) :
    ∀ᵐ g ∂imageHaar t, ∀ᵐ x ∂Pstd, ∀ c : ℝ,
      lengthOf ha hb (view a g (x,c)) =
      (lengthOf ha hb (pulled g target (charge a) rays (x,c + offset a g target))).withDensity
        (insertWeight a g) := by
  haveI := mode_ne (charge a)
  filter_upwards [insertedGraph_pulled ha hb t] with g hg
  unfold source at hg
  filter_upwards [Measure.ae_ae_of_ae_prod hg] with x hx c
  obtain ⟨b,hb'⟩ := hx.exists
  have he : pulled g target (charge a) rays (x,c + offset a g target) =
      fun i => pulled g target (charge a) rays (x,b) i + (c + offset a g target - b) := by
    funext i
    simp only [pulled]
    ring
  have hv : pulled g target (charge a) rays (x,c + offset a g target) ∈ insertedGraph ha hb g :=
    he.symm ▸ insertedGraph_shift ha hb hb' _
  rw [view,carried_decomp a g target rays_lt]
  exact Eq.symm hv

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmBoundaryFactors -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass
set_option maxHeartbeats 480000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local instance bCountPalmMarkedTransport : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology


open MobiusChart ModeChange CriticalLocalization RadialMeasure
/-! Deterministic boundary identities for the three singular weights. -/
theorem weight_pot (a : ℝ) (g : Triple) (v : B) :
    insertWeight a g v = stretch a (pot a g v.val) := by
  unfold insertWeight stretch product pair kernel pot
  simp only [Complex.ofReal_one,one_mul,← Real.exp_add]
  congr 2
  unfold CriticalLocalization.marks pole MobiusChart.second MobiusChart.third
  ring

def correction (a : ℝ) (g : Triple) (v : ℂ) :=
  offset a g target - 3*a/2 * logTerm g target v

def regularWeight (a : ℝ) (g : Triple) (v : B) := stretch a (correction a g v.val)

theorem regular_meas (a : ℝ) (g : Triple) : Measurable (regularWeight a g) := by
  have h : Measurable (fun v : B => logTerm g target v.val) :=
    (continuous_iff_continuousAt.mpr (fun v : B =>
      ((((analytic_closed g target (mem_closedBall_zero_iff.mpr v.property.le)).deriv.continuousAt.norm).log
        (norm_ne_zero_iff.mpr (deriv_closed_ne_zero g target
          (mem_closedBall_zero_iff.mpr v.property.le)))).comp
            continuous_subtype_val.continuousAt))).measurable
  exact (measurable_const.mul
    (measurable_const.sub (measurable_const.mul h))).exp.ennreal_ofReal

theorem boundary_factor (a : ℝ) (g : Triple) {v : B}
    (h₁ : v ≠ (marks g).1) (h₂ : v ≠ (marks g).2.1) (h₃ : v ≠ (marks g).2.2) :
    regularWeight a g v * insertWeight a g v =
      insertWeight a target (edge g target v) := by
  have hn₁ : v.val ≠ pole g := fun h => h₁ (Subtype.ext h)
  have hn₂ : v.val ≠ MobiusChart.second g := fun h => h₂ (Subtype.ext h)
  have hn₃ : v.val ≠ MobiusChart.third g := fun h => h₃ (Subtype.ext h)
  have he : correction a g v.val + pot a g v.val =
      pot a target (MobiusChart.normalize g target v.val) := by
    obtain ⟨hp,hs,ht⟩ := normalize_marks g target
    unfold pot
    rw [← hp,← hs,← ht,log_chord g target (w := pole g) v.property.le g.property.1.le hn₁,
      log_chord g target (w := MobiusChart.second g) v.property.le g.property.2.1.le hn₂,
      log_chord g target (w := MobiusChart.third g) v.property.le g.property.2.2.1.le hn₃]
    unfold correction offset markSum
    ring
  rw [regularWeight,weight_pot,weight_pot,stretch,stretch,stretch,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,← mul_add,he]
  rfl

theorem measure_factor (a : ℝ) (g : Triple) (μ : Measure B) [NoAtoms μ] :
    (((μ.map (edge target g)).withDensity (regularWeight a g)).withDensity (insertWeight a g)) =
    (μ.withDensity (insertWeight a target)).map (edge target g) := by
  rw [← withDensity_mul _ (regular_meas a g) (weight_meas a g),
    SequenceLaw.map_density_comp μ (edge_meas target g)
      (show Measurable (regularWeight a g * insertWeight a g) from
        (regular_meas a g).mul (weight_meas a g))]
  apply congrArg (Measure.map (edge target g))
  apply withDensity_congr_ae
  have hn (w : B) : ∀ᵐ v ∂μ, edge target g v ≠ w := by
    have he : ∀ᵐ v ∂μ, v ≠ edge g target w := by simp [ae_iff]
    filter_upwards [he] with v hv h
    exact hv ((undo target g v).symm.trans (congrArg (edge g target) h))
  filter_upwards [hn (marks g).1,hn (marks g).2.1,hn (marks g).2.2] with v h₁ h₂ h₃
  rw [Function.comp_apply,Pi.mul_apply,boundary_factor a g h₁ h₂ h₃,undo]

theorem target_density {a : ℝ} (ha : 0 < a) (hb : a < 2) :
    ∀ᵐ x ∂Pstd, (sub_limit ha hb x : Measure B).withDensity (insertWeight a target) =
      sub_inserted ha hb x := by
  filter_upwards [anchor_eq target_primitive ha hb] with x hx
  have he := congrArg Prod.snd ((insertedAt_target ha hb x).trans hx)
  rw [insertedAt,product_density] at he
  exact he

theorem with_correction {a : ℝ} (ha : 0 < a) (hb : a < 2) (g : Triple) :
    ∀ᵐ x ∂Pstd, ∀ c : ℝ,
      ((lengthOf ha hb (pulled g target (boundaryCharge a) rays (x,c))).withDensity
        (regularWeight a g)).withDensity (insertWeight a g) =
        stretch a c • (sub_inserted ha hb x).map (edge target g) := by
  filter_upwards [covariance_all_constants ha hb g target,sub_atomless ha hb,
    target_density ha hb] with x hx hn he c
  rw [hx c,withDensity_smul_measure,withDensity_smul_measure,measure_factor,he]

theorem probe_correction (a : ℝ) (g : Triple) (x : Ω) (c : ℝ) :
    pulled g target (charge a) rays (x,c + offset a g target) =
    fun i => pulled g target (boundaryCharge a) rays (x,c) i + correction a g (rays i) := by
  funext i
  simp only [pulled,charge,correction]
  ring

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSmooth -/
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
local instance bCountPalmSmooth : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSmooth : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSmooth : Nonempty B := ⟨unitMark⟩
local instance probPalmSmooth : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

/-! Passing a continuous field shift through the radial cutoff limit. -/
def smoothFactor (a : ℝ) (d : C(ℂ, ℝ)) : C(ℝ × B, ℝ≥0) :=
  ⟨fun p => (Real.exp (a/2 * d (ray p.1 p.2))).toNNReal, by
    apply continuous_real_toNNReal.comp
    unfold ray
    fun_prop⟩

def smoothTest (a : ℝ) (d : C(ℂ, ℝ)) (r : ℝ) : B →ᵇ ℝ≥0 :=
  .mkOfCompact ((smoothFactor a d).curry r)

theorem smooth_at (a : ℝ) (d : C(ℂ, ℝ)) (r : ℝ) (z : B) :
    (smoothTest a d r z : ℝ) = Real.exp (a/2 * d (ray r z)) :=
  Real.coe_toNNReal _ (Real.exp_pos _).le

theorem smooth_shift (a : ℝ) {x y : Ω} (hx : x ∉ exceptional) (hy : y ∉ exceptional)
    (d : C(ℂ, ℝ)) (he : ∀ i, observe y i = observe x i + d (rays i)) (n : ℕ) (z : B) :
    W a (radiusAt n) y z = W a (radiusAt n) x z * (smoothTest a d (radiusAt n) z : ℝ) := by
  have hr : radiusAt n ∈ Irad := ⟨r_nonneg n,r_lt n⟩
  have hd : Continuous (fun p => d (ray (radiusAt n) p)) := by unfold ray; fun_prop
  have hh : obs (ray (radiusAt n) z) y = obs (ray (radiusAt n) z) x + d (ray (radiusAt n) z) := by
    refine congrFun ((denseRange_denseSeq B).equalizer
      (obs_ray_cont hr hy) ((obs_ray_cont hr hx).add hd) ?_) z
    funext j
    simpa only [observe,rays,allRays,Nat.unpair_pair,Function.comp_apply,Pi.add_apply,pt,ray]
      using he (Nat.pair n j)
  rw [obs_eq hx (ray_lt hr z),obs_eq hy (ray_lt hr z)] at hh
  rw [W,W,radial_eq hy hr,radial_eq hx hr,smooth_at,weight,weight,← Real.exp_add]
  unfold ray at hh ⊢
  rw [hh]
  congr 1
  ring

theorem smooth_cutoff (a : ℝ) {x y : Ω} (hx : x ∉ exceptional) (hy : y ∉ exceptional) (d : C(ℂ, ℝ))
    (he : ∀ i, observe y i = observe x i + d (rays i)) (n : ℕ) (hr : radiusAt n ∈ Irad)
    (f : B →ᵇ ℝ≥0) :
    (cutoff a (radiusAt n) hr y).testAgainstNN f =
      (cutoff a (radiusAt n) hr x).testAgainstNN (smoothTest a d (radiusAt n) * f) := by
  apply ENNReal.coe_injective
  rw [FiniteMeasure.testAgainstNN_coe_eq,FiniteMeasure.testAgainstNN_coe_eq]
  have hc (y : Ω) : (cutoff a (radiusAt n) hr y : Measure B) =
      mCircle.withDensity (fun z => ENNReal.ofReal (W a (radiusAt n) y z)) := rfl
  simp_rw [hc]
  rw [lintegral_withDensity_eq_lintegral_mul _
      (W_continuous a hr _).measurable.ennreal_ofReal f.continuous.measurable.coe_nnreal_ennreal,
    lintegral_withDensity_eq_lintegral_mul _ (W_continuous a hr _).measurable.ennreal_ofReal
      (smoothTest a d (radiusAt n) * f).continuous.measurable.coe_nnreal_ennreal]
  apply lintegral_congr
  intro z
  rw [Pi.mul_apply, Pi.mul_apply,smooth_shift a hx hy d he n,ENNReal.ofReal_mul (W_pos _ _ _ _).le,
    ENNReal.ofReal_coe_nnreal,BoundedContinuousFunction.mul_apply,ENNReal.coe_mul,mul_assoc]

theorem smooth_limit (a : ℝ) {x y : Ω} (hx : x ∉ exceptional) (hy : y ∉ exceptional) (d : C(ℂ, ℝ))
    (he : ∀ i, observe y i = observe x i + d (rays i))
    {k : ℕ → ℕ} (hk : StrictMono k) {μ ν : FiniteMeasure B}
    (hμ : recover a k x μ) (hν : recover a k y ν) :
    (ν : Measure B) = (μ : Measure B).withDensity (fun z => (smoothTest a d 1 z : ℝ≥0∞)) := by
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro f
  have h₁ := FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mp hν f
  have hmul : Tendsto (fun i => smoothTest a d (radiusAt (k i)) * f) atTop
      (𝓝 (smoothTest a d 1 * f)) := by
    apply BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
    have hF := ((smoothFactor a d).curry.continuous.tendsto 1).comp
      (radius_limit.comp hk.tendsto_atTop)
    exact ContinuousMap.tendsto_iff_tendstoUniformly.mp
      (hF.mul (tendsto_const_nhds (x := f.toContinuousMap)))
  have h₂ := CriticalLength.varying_test hμ hmul
  have h := tendsto_nhds_unique h₁ (h₂.congr' (Eventually.of_forall fun i =>
    (smooth_cutoff a hx hy d he (k i) ⟨r_nonneg _,r_lt _⟩ f).symm))
  rw [← FiniteMeasure.testAgainstNN_coe_eq,h,FiniteMeasure.testAgainstNN_coe_eq,
    lintegral_withDensity_eq_lintegral_mul _ (smoothTest a d 1).continuous.measurable.coe_nnreal_ennreal
      f.continuous.measurable.coe_nnreal_ennreal]
  exact lintegral_congr fun z => by
    rw [BoundedContinuousFunction.mul_apply,ENNReal.coe_mul,Pi.mul_apply]


end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSupport -/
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
local instance bCountPalmSupport : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSupport : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSupport : Nonempty B := ⟨unitMark⟩
local instance probPalmSupport : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

/-! A common conull graph for reading the radial limit in different charts. -/
open FullField
variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

def represents (k : ℕ → ℕ) (v : Ω) :=
  ∃ y : Ω, y ∉ exceptional ∧ observe y = recenter v ∧
    recover a k y ((observed_limit ha hb).choose (recenter v))

theorem support_set :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ D : Set Ω, MeasurableSet D ∧
      (∀ᵐ x ∂Pstd, observe x ∈ D) ∧
      ∀ v : Ω, recenter v ∈ D → represents ha hb k v := by
  obtain ⟨k,hk,he⟩ := sub_converges ha hb radiusAt (fun n => ⟨r_nonneg n,r_lt n⟩)
    radius_limit id strictMono_id
  let good := fun x => x ∉ exceptional ∧
    recover a k x (sub_limit ha hb x) ∧
    (observed_limit ha hb).choose (observe x) = sub_limit ha hb x
  have hg : ∀ᵐ x ∂Pstd, good x :=
    regular_ae.and (he.and (observed_limit ha hb).choose_spec.2)
  obtain ⟨N,hN,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hg)
  obtain ⟨D,hd,hsub,hfull⟩ := graph_part observe_meas hm.compl
    (measure_eq_zero_iff_ae_notMem.mp hz)
  refine ⟨k,hk,D,hd,hfull,?_⟩
  intro v hv
  obtain ⟨y,hy,hyv⟩ := hsub hv
  have h : good y := by_contra fun hn => hy (hN hn)
  refine ⟨y,h.1,hyv,?_⟩
  rw [← hyv,h.2.2]
  exact h.2.1

theorem recentered_chart (t g : Triple) (q : ℝ) {D : Set Ω} (hd : MeasurableSet D)
    (hfull : ∀ᵐ x ∂Pstd, observe x ∈ D) :
    ∀ᵐ x ∂Pstd, ∀ c : ℝ, recenter (pulled t g q rays (x,c)) ∈ D := by
  have hm : Measurable recenter :=
    measurable_pi_lambda _ fun i => (measurable_pi_apply i).sub (measurable_pi_apply 0)
  have hp : ∀ᵐ p ∂source q, recenter (pulled t g q rays p) ∈ D := by
    apply (ae_map_iff (pulled_measurable t g q rays).aemeasurable (hm hd)).mp
    rw [countable_cov t g _ rays rays_lt rays_zero]
    apply (ae_map_iff (plain_measurable rays).aemeasurable (hm hd)).mpr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hfull.and regular_ae)] with p h
    have he : recenter (plain rays p) = observe p.1 := by
      funext i
      simp [recenter,plain,observe,rays_zero,obs_eq h.2 (show ‖(0:ℂ)‖ < 1 by simp),field_zero]
    exact he.symm ▸ h.1
  haveI := mode_ne q
  unfold source at hp
  filter_upwards [Measure.ae_ae_of_ae_prod hp] with x hx c
  obtain ⟨b,hb'⟩ := hx.exists
  have he : recenter (pulled t g q rays (x,c)) = recenter (pulled t g q rays (x,b)) := by
    funext i
    simp only [recenter,pulled]
    ring
  rw [he]
  exact hb'

end DiskDet.TripleAction.Palm

end
end
