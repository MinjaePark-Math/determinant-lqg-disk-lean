import DiskDet.PalmGeometry
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import DiskDet.UnmodifiedBoundary

/-! ## PalmHaarDensity -/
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
local instance bCountPalmGeometry : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology


open MobiusChart CriticalLocalization PerimeterDraw
/-! The cyclic triple of uniform boundary points, weighted by the reciprocal
product of the three chords, gives Haar measure up to a positive scalar. -/

theorem logVolume_move (t g r : Triple) :
    logVolume (act t g r) = logVolume r -
      (logTerm t g (pole r) + logTerm t g (MobiusChart.second r) + logTerm t g (MobiusChart.third r)) := by
  have h₁ : ‖pole r‖ ≤ 1 := r.property.1.le
  have h₂ : ‖MobiusChart.second r‖ ≤ 1 := r.property.2.1.le
  have h₃ : ‖MobiusChart.third r‖ ≤ 1 := r.property.2.2.1.le
  have h₄ : MobiusChart.second r ≠ pole r := r.property.2.2.2.1.symm
  have h₅ : MobiusChart.third r ≠ pole r := r.property.2.2.2.2.1.symm
  have h₆ : MobiusChart.third r ≠ MobiusChart.second r :=
    fun e => (marks_distinct r).2.2 (Subtype.ext e.symm)
  unfold logVolume exponent
  rw [show pole (act t g r) = MobiusChart.normalize t g (pole r) from rfl,
    show MobiusChart.second (act t g r) = MobiusChart.normalize t g (MobiusChart.second r) from rfl,
    show MobiusChart.third (act t g r) = MobiusChart.normalize t g (MobiusChart.third r) from rfl,
    log_chord t g h₂ h₁ h₄,log_chord t g h₃ h₁ h₅,log_chord t g h₃ h₂ h₆]
  ring

theorem jac_exp (t g : Triple) (w : B) :
    jac t g w = ENNReal.ofReal (Real.exp (logTerm t g w.val)) := by
  rw [jac,logTerm,Real.exp_log (norm_pos_iff.mpr (deriv_closed_ne_zero t g
    (mem_closedBall_zero_iff.mpr w.property.le)))]

theorem compensated (t g r : Triple) :
    jacThree t g (marks r) * volumeFactor (act t g r) = volumeFactor r := by
  rw [volumeFactor,volumeFactor,logVolume_move,jacThree,jac_exp,jac_exp,jac_exp,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  congr 2
  unfold CriticalLocalization.marks pole MobiusChart.second MobiusChart.third
  ring

theorem sorted_compensated (t g r : Triple) {w : Points} (hw : distinct w) :
    jacThree t g w * volumeFactor (act t g (cyclic r w)) = volumeFactor (cyclic r w) := by
  have h : jacThree t g w = jacThree t g (marks (cyclic r w)) := by
    rcases cyclic_cases r hw with he | he
    · exact congrArg _ he
    · conv_lhs => rw [he]
      exact congrArg (_ * ·) (mul_comm _ _)
  rw [h,compensated]

def sorted (r : Triple) := positions.map (cyclic r)
def weighted (r : Triple) := (sorted r).withDensity volumeFactor
instance sorted_prob (r : Triple) : IsProbabilityMeasure (sorted r) :=
  Measure.isProbabilityMeasure_map (cyclic_meas r).aemeasurable

instance weighted_local (r : Triple) : IsLocallyFiniteMeasure (weighted r) :=
  IsLocallyFiniteMeasure.withDensity_ofReal (Real.continuous_exp.comp volume_cont)

theorem weighted_ne (r : Triple) : weighted r ≠ 0 := by
  intro h
  obtain ⟨x,hx⟩ := ((withDensity_eq_zero_iff volume_meas.aemeasurable).mp h).exists
  exact (ENNReal.ofReal_pos.mpr (Real.exp_pos (logVolume x))).ne' hx

theorem weighted_int (r : Triple) {F : Triple → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ v, F v ∂weighted r) =
      ∫⁻ w, volumeFactor (cyclic r w) * F (cyclic r w) ∂positions := by
  have hm : Measurable (volumeFactor * F) := volume_meas.mul hf
  rw [weighted,lintegral_withDensity_eq_lintegral_mul _ volume_meas hf,sorted,
    lintegral_map hm (cyclic_meas r)]
  rfl

theorem invariant_int (t g r : Triple) {F : Triple → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ v, F v ∂weighted r) = ∫⁻ v, F (act t g v) ∂weighted r := by
  have hm : Measurable (fun w => volumeFactor (cyclic r w) * F (cyclic r w)) :=
    (volume_meas.comp (cyclic_meas r)).mul (hf.comp (cyclic_meas r))
  have ha : Measurable (fun v => F (act t g v)) :=
    hf.comp (continuous_act continuous_const continuous_const continuous_id).measurable
  rw [weighted_int r hf,weighted_int r ha,positions_change t g hm]
  apply lintegral_congr_ae
  filter_upwards [positions_good] with w hw
  rw [move_cyclic r t g hw,← mul_assoc,sorted_compensated t g r hw]

theorem invariant_map (t g r : Triple) : (weighted r).map (act t g) = weighted r := by
  have ha : Measurable (act t g) :=
    (continuous_act continuous_const continuous_const continuous_id).measurable
  ext s hs
  have hf : Measurable (s.indicator (1 : Triple → ℝ≥0∞)) :=
    (show Measurable (1 : Triple → ℝ≥0∞) from measurable_const).indicator hs
  rw [← lintegral_indicator_one hs,lintegral_map hf ha,← invariant_int t g r hf,
    lintegral_indicator_one hs]

theorem proportional (t r : Triple) :
    ∃ k : ℝ≥0∞, k ≠ 0 ∧ k ≠ ∞ ∧ weighted r = k • imageHaar t := by
  letI := groupAt t
  letI := topological t
  letI := localCompact
  letI : (imageHaar t).IsHaarMeasure := by unfold imageHaar; infer_instance
  letI : (weighted r).IsMulLeftInvariant := ⟨fun g => invariant_map t g r⟩
  let k := Measure.haarScalarFactor (weighted r) (imageHaar t)
  have he : weighted r = k • imageHaar t := Measure.isMulLeftInvariant_eq_smul _ _
  have hn : k ≠ 0 := fun h => weighted_ne r (by rw [he,h,zero_smul])
  refine ⟨k,ENNReal.coe_ne_zero.mpr hn,ENNReal.coe_ne_top,he.trans ?_⟩
  ext s
  exact Measure.nnreal_smul_coe_apply _ _ _

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmOrbit -/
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
local instance bCountPalmHaarDensity : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology


open MobiusChart CriticalLocalization PerimeterDraw
/-! Factorization of the harmonic observations in the fixed chart and
the random automorphism, with the infinite measure and constants retained. -/

theorem volume_pos (r : Triple) : 0 < volumeFactor r := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
theorem density_pos (a : ℝ) (r : Triple) : 0 < density a r := by
  rw [density_exp]
  exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
theorem jacobian_volume (t g : Triple) :
    jacobian t g * volumeFactor g = volumeFactor t := by
  have he : jacobian t g = jacThree t g (marks t) := by
    rw [jacobian,markSum,jacThree,jac_exp,jac_exp,jac_exp,← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,add_assoc]
    rfl
  rw [he]
  simpa only [act_source] using compensated t g t

variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

theorem measurable_marginal : Measurable (marginal ha hb) := by
  unfold marginal
  fun_prop

theorem measurable_integral {F : Triple × Ω → ℝ≥0∞} (hf : Measurable F) :
    Measurable (fun g => targetIntegral ha hb (fun v => F (g,v))) := by
  haveI := sub_tilt_probability ha hb
  have hu : Measurable (fun p : (Triple × ℝ) × Ω => (markedRecord ha hb p.2,p.1.2)) :=
    ((markedRecord_meas ha hb).comp measurable_snd).prodMk measurable_fst.snd
  have hm : Measurable (fun p : (Triple × ℝ) × Ω =>
      F (p.1.1,(rebase a p.1.2 (markedRecord ha hb p.2)).1)) :=
    hf.comp (measurable_fst.fst.prodMk (measurable_fst.comp ((rebase_joint a).comp hu)))
  exact (((measurable_marginal ha hb).comp measurable_snd).mul
    hm.lintegral_prod_right').lintegral_prod_right'

def coefficient (a : ℝ) := density a target * (volumeFactor target)⁻¹

theorem coefficient_pos (a : ℝ) : 0 < coefficient a :=
  ENNReal.mul_pos (density_pos a target).ne' (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
theorem coefficient_finite (a : ℝ) : coefficient a ≠ ∞ := by
  rw [coefficient,density_exp]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr (volume_pos _).ne')

theorem at_triple (g : Triple) {F : Ω → ℝ≥0∞} (hf : Measurable F) :
    density a g * (∫⁻ p, F (carried a target g rays p) ∂source (charge a)) =
    coefficient a * (volumeFactor g * targetIntegral ha hb F) := by
  have hj : jacobian target g ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  apply (ENNReal.mul_right_inj hj (show jacobian target g ≠ ∞ from ENNReal.ofReal_ne_top)).mp
  rw [← mul_assoc,chart_integral ha hb g hf,coefficient]
  calc
    _ = density a target * ((volumeFactor target)⁻¹ * volumeFactor target) *
        targetIntegral ha hb F := by
      rw [ENNReal.inv_mul_cancel (volume_pos _).ne' ENNReal.ofReal_ne_top,mul_one]
    _ = _ := by
      rw [← jacobian_volume target g]
      ac_rfl

theorem orbit_factorization (t : Triple) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧ ∀ F : Triple × Ω → ℝ≥0∞, Measurable F →
      (∫⁻ g, density a g * (∫⁻ p, F (g,carried a target g rays p) ∂source (charge a)) ∂sorted t) =
      c * ∫⁻ g, targetIntegral ha hb (fun v => F (g,v)) ∂imageHaar t := by
  obtain ⟨k,hk,ht,he⟩ := proportional t t
  refine ⟨coefficient a * k,ENNReal.mul_pos (coefficient_pos a).ne' hk,
    ENNReal.mul_ne_top (coefficient_finite a) ht,?_⟩
  intro F hf
  have hm := measurable_integral ha hb hf
  have h := congrArg (fun μ : Measure Triple =>
    ∫⁻ g, targetIntegral ha hb (fun v => F (g,v)) ∂μ) he
  dsimp only at h
  rw [weighted,lintegral_withDensity_eq_lintegral_mul _ volume_meas hm,
    lintegral_smul_measure,smul_eq_mul] at h
  rw [mul_assoc,← h,← lintegral_const_mul _ (show Measurable
    (volumeFactor * fun g => targetIntegral ha hb (fun v => F (g,v))) from volume_meas.mul hm)]
  exact lintegral_congr fun g => at_triple ha hb g (hf.comp measurable_prodMk_left)

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmOrdered -/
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
local instance bCountPalmOrbit : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology


open MobiusChart PerimeterDraw CriticalLocalization FullField
local instance probOrdered : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
/-! Cyclic sorting of labelled samples in the harmonic Palm formula. -/

theorem factor_reverse (a : ℝ) (w z : B) : factor a w z = factor a z w := by
  simp only [factor,kernel,Complex.ofReal_one,one_mul,norm_sub_rev z.val w.val]

theorem ordered_factor (a : ℝ) (t : Triple) {w : Points} (h : distinct w) :
    interaction a w.1 w.2.1 w.2.2 = density a (cyclic t w) := by
  rcases cyclic_cases t h with he | he
  · conv_lhs => rw [he]
    rfl
  conv_lhs => rw [he]
  simp only [interaction,swap,density]
  rw [factor_reverse a (marks (cyclic t w)).2.2 (marks (cyclic t w)).2.1,mul_comm
    (factor a (marks (cyclic t w)).1 (marks (cyclic t w)).2.2)]

theorem density_meas (a : ℝ) : Measurable (density a) := by
  have hm := marks_cont.measurable
  exact ((((measurable_kernel a 1).comp (hm.fst.prodMk hm.snd.fst)).ennreal_ofReal).mul
    ((measurable_kernel a 1).comp (hm.fst.prodMk hm.snd.snd)).ennreal_ofReal).mul
      ((measurable_kernel a 1).comp (hm.snd.fst.prodMk hm.snd.snd)).ennreal_ofReal

theorem readings_joint (a : ℝ) : Measurable (fun p : Triple × (Ω × ℝ) =>
    readings a p.1 rays p.2) := by
  apply measurable_pi_lambda
  intro i
  have hp : Continuous pole := continuous_subtype_val.fst
  have hs : Continuous MobiusChart.second := continuous_subtype_val.snd.fst
  have ht : Continuous MobiusChart.third := continuous_subtype_val.snd.snd
  have hm : Measurable (fun t => pot a t (rays i)) := by unfold pot; fun_prop
  exact (((measurable_pi_apply i).comp (plain_measurable rays)).comp measurable_snd).add
    (hm.comp measurable_fst)

def testAt (a : ℝ) (F : Triple × Ω → ℝ≥0∞) (g : Triple) :=
  density a g * (∫⁻ p, F (g,readings a g rays p) ∂source (charge a))

theorem testAt_meas (a : ℝ) {F : Triple × Ω → ℝ≥0∞} (hf : Measurable F) :
    Measurable (testAt a F) := by
  haveI : SigmaFinite (source (charge a)) := by unfold source; infer_instance
  exact (density_meas a).mul
    (hf.comp (measurable_fst.prodMk (readings_joint a))).lintegral_prod_right'

variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

theorem sorted_readings (t : Triple) {w : Points} (h : distinct w) (p : Ω × ℝ) :
    (move a p.2 (triplePush a w.1 w.2.1 w.2.2 (record ha hb p.1))).1 =
      readings a (cyclic t w) rays p := by
  rw [readings_at ha hb]
  rcases cyclic_cases t h with he|he
  · conv_lhs => rw [he]
    rfl
  conv_lhs => rw [he]
  funext i
  simp only [move,insertedAt,triplePush,push,addRoot,swap]
  ring

def sortedDraw (a : ℝ) (t : Triple) (p : R) (F : Triple × Ω → ℝ≥0∞) :=
  draw a p (fun w => F (cyclic t (w.1,w.2.1,w.2.2.1),w.2.2.2.1))

theorem positions_int {f : Points → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w, f w ∂positions) =
    ∫⁻ w, ∫⁻ z, ∫⁻ u, f (w,z,u) ∂mCircle ∂mCircle ∂mCircle := by
  rw [positions,lintegral_prod _ hf.aemeasurable]
  exact lintegral_congr fun w => lintegral_prod _ (hf.comp measurable_prodMk_left).aemeasurable

theorem source_int (q : ℝ) {G : Ω × ℝ → ℝ≥0∞} (hg : Measurable G) :
    (∫⁻ p, G p ∂source q) = ∫⁻ x, ∫⁻ c : ℝ, ENNReal.ofReal (Real.exp (-q*c)) *
      G (x,c) ∂volume ∂Pstd := by
  rw [source,lintegral_prod _ hg.aemeasurable]
  refine lintegral_congr fun x => ?_
  exact lintegral_withDensity_eq_lintegral_mul _ (show Measurable
    (fun c : ℝ => ENNReal.ofReal (Real.exp (-q*c))) by fun_prop)
    (hg.comp measurable_prodMk_left)


def sortedTest (t : Triple) (F : Triple × Ω → ℝ≥0∞) (w : B × B × B × R) :=
  F (cyclic t (w.1,w.2.1,w.2.2.1),w.2.2.2.1)

theorem sortedTest_meas (t : Triple) {F : Triple × Ω → ℝ≥0∞} (hf : Measurable F) :
    Measurable (sortedTest t F) := hf.comp
    (((cyclic_meas t).comp (measurable_fst.prodMk
      (measurable_snd.fst.prodMk measurable_snd.snd.fst))).prodMk measurable_snd.snd.snd.fst)

def integrated (a : ℝ) (U : B × B × B × R → ℝ≥0∞) (w : B × B × B × R) :=
  ∫⁻ c : ℝ, ENNReal.ofReal (Real.exp (-charge a*c)) *
    U (w.1,w.2.1,w.2.2.1,move a c w.2.2.2)

theorem integrated_meas (a : ℝ) {U : B × B × B × R → ℝ≥0∞} (hu : Measurable U) :
    Measurable (integrated a U) := by
    exact Measurable.lintegral_prod_right' <| ((measurable_const.mul measurable_snd).exp.ennreal_ofReal).mul
      (hu.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
        (measurable_fst.snd.snd.fst.prodMk ((move_meas a).comp
          (measurable_fst.snd.snd.snd.prodMk measurable_snd))))))

theorem integrated_draw (t : Triple) {F : Triple × Ω → ℝ≥0∞} (hf : Measurable F) (x : Ω) :
    sortedDraw a t (record ha hb x) F =
    ∫⁻ w, ∫⁻ z, ∫⁻ u, integrated a (sortedTest t F) (w,z,u,record ha hb x)
      ∂(record ha hb x).2 ∂(record ha hb x).2 ∂(record ha hb x).2 := by
  haveI : IsFiniteMeasure (record ha hb x).2 :=
    (inferInstance : IsFiniteMeasure (sub_limit ha hb x : Measure B))
  unfold integrated
  rw [show -charge a = 3*a/2-ModeChange.boundaryCharge a by unfold charge; ring]
  exact draw_eq (record ha hb x) (sortedTest_meas t hf)


theorem inner_helper (a : ℝ) (t : Triple) (F : Triple × Ω → ℝ≥0∞)
    (hf : Measurable F) (w z u : B) (P : Ω → R) (g : Triple)
    (he : interaction a w z u = density a g)
    (hs : cyclic t (w,z,u) = g)
    (hread : ∀ x c, (move a c (P x)).1 = readings a g rays (x,c)) :
    interaction a w z u * (∫⁻ x, integrated a (sortedTest t F) (w,z,u,P x) ∂Pstd) =
    testAt a F g := by
  have hG : Measurable (fun p => F (g,readings a g rays p)) :=
    hf.comp (measurable_const.prodMk (readings_meas a g rays))
  have hsrc := source_int (charge a) hG
  simp only [integrated,sortedTest,testAt,he,hs,hread]
  exact congrArg (density a g * ·) hsrc.symm

set_option maxHeartbeats 70000 in
theorem sorted_inner (t : Triple) {F : Triple × Ω → ℝ≥0∞} (hf : Measurable F)
    (w z u : B) (hd : distinct (w,z,u)) :
    interaction a w z u *
      (∫⁻ x, integrated a (sortedTest t F) (w,z,u,triplePush a w z u (record ha hb x)) ∂Pstd) =
    testAt a F (cyclic t (w,z,u)) := by
  have he := ordered_factor a t (w := (w,z,u)) hd
  dsimp only at he
  exact inner_helper a t F hf w z u
    (fun x => triplePush a w z u (record ha hb x)) (cyclic t (w,z,u))
    he rfl (fun x c => sorted_readings ha hb t (w := (w,z,u)) hd (x,c))

theorem ordered_draw (t : Triple) {F : Triple × Ω → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, sortedDraw a t (record ha hb x) F ∂Pstd) =
    ∫⁻ g, testAt a F g ∂sorted t := by
  refine (lintegral_congr (integrated_draw ha hb t hf)).trans
    ((three ha hb (integrated_meas a (sortedTest_meas t hf))).trans ?_)
  have ht : Measurable (fun w => testAt a F (cyclic t w)) :=
    (testAt_meas a hf).comp (cyclic_meas t)
  rw [sorted,lintegral_map (testAt_meas a hf) (cyclic_meas t),positions_int ht]
  have hn (v : B) : ∀ᵐ z ∂mCircle, v ≠ z := by simp [ae_iff]
  refine lintegral_congr fun w => lintegral_congr_ae ?_
  filter_upwards [hn w] with z hwz
  apply lintegral_congr_ae
  filter_upwards [hn w,hn z] with u hwu hzu
  have hd : distinct (w,z,u) := ⟨hwz,hwu,hzu⟩
  exact sorted_inner ha hb t hf w z u hd

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmImage -/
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
local instance bCountPalmOrdered : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology


open MobiusChart PerimeterDraw CriticalLocalization ModeChange
/-! Embed the fixed target at an arbitrary cyclic triple. -/
def view (a : ℝ) (g : Triple) (p : Ω × ℝ) := carried a g target rays p

theorem value_joint : Measurable (fun p : Ω × ℂ => obs p.2 p.1) := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.limUnder
  intro n
  apply Continuous.stronglyMeasurable
  apply continuous_finset_sum
  intro i _
  exact (continuous_apply i |>.comp continuous_fst).smul
    ((continuous_mode i).comp continuous_snd)

theorem view_explicit (a : ℝ) (g : Triple) (p : Ω × ℝ) (i : ℕ) :
    view a g p i =
      obs (MobiusChart.normalize g target (rays i)) p.1 + p.2 +
      -a * Real.log ‖1-(MobiusChart.normalize g target (rays i))^3‖ +
      boundaryCharge a * logTerm g target (rays i) := by
  simp only [view,carried,readings,Function.comp_apply,insertSeq,plain,
    target_pot a (normalize_interior g target (rays_lt i))]

theorem view_meas (a : ℝ) : Measurable (fun p : Triple × (Ω × ℝ) => view a p.1 p.2) := by
  apply measurable_pi_lambda
  intro i
  have hc : Continuous (fun g => MobiusChart.normalize g target (rays i)) :=
    continuous_eval continuous_id continuous_const continuous_const (fun _ => (rays_lt i).le)
  have hd : Continuous (fun g => logTerm g target (rays i)) :=
    continuous_iff_continuousAt.mpr fun _ =>
      tendsto_log_norm_inverse_deriv tendsto_const_nhds tendsto_id (mem_ball_zero_iff.mpr (rays_lt i))
  have hm : Measurable (fun p : Triple × (Ω × ℝ) => MobiusChart.normalize p.1 target (rays i)) :=
    hc.measurable.comp measurable_fst
  have hl : Measurable (fun p : Triple × (Ω × ℝ) => logTerm p.1 target (rays i)) :=
    hd.measurable.comp measurable_fst
  simp only [view_explicit]
  exact (((value_joint.comp (measurable_snd.fst.prodMk hm)).add measurable_snd.snd).add
    (measurable_const.mul (measurable_const.sub (hm.pow_const 3)).norm.log)).add
    (measurable_const.mul hl)

def imageTest (a : ℝ) (F : Triple × Ω → ℝ≥0∞) (g : Triple) :=
  ∫⁻ p, F (g,view a g p) ∂source (charge a)

local instance probImage : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
theorem imageTest_meas (a : ℝ) {F : Triple × Ω → ℝ≥0∞} (hf : Measurable F) :
    Measurable (imageTest a F) := by
  haveI : SigmaFinite (source (charge a)) := by unfold source; infer_instance
  exact (hf.comp (measurable_fst.prodMk (view_meas a))).lintegral_prod_right'

theorem test_image {a : ℝ} (ha : 0 < a) (g : Triple)
    {F : Triple × Ω → ℝ≥0∞} (hf : Measurable F) :
    testAt a F g = coefficient a * (volumeFactor g * imageTest a F g) := by
  have h : Measurable (fun x => F (g,x)) := hf.comp measurable_prodMk_left
  have he := transport_test ha g target rays_lt rays_zero h
  have hv : volumeFactor g = jacobian g target * volumeFactor target := (jacobian_volume g target).symm
  unfold testAt
  rw [← he,hv,coefficient]
  change _ * imageTest a F g = _
  calc
    _ = (jacobian g target * density a target * imageTest a F g) *
        ((volumeFactor target)⁻¹ * volumeFactor target) := by
      rw [ENNReal.inv_mul_cancel (volume_pos _).ne' ENNReal.ofReal_ne_top,mul_one]
    _ = _ := by ac_rfl

variable {a : ℝ} (ha : 0 < a) (hb : a < 2)
theorem embedding (t : Triple) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧ ∀ F : Triple × Ω → ℝ≥0∞, Measurable F →
      (∫⁻ x, sortedDraw a t (record ha hb x) F ∂Pstd) =
        c * ∫⁻ g, imageTest a F g ∂imageHaar t := by
  obtain ⟨k,hk,ht,he⟩ := proportional t t
  refine ⟨coefficient a * k,ENNReal.mul_pos (coefficient_pos a).ne' hk,
    ENNReal.mul_ne_top (coefficient_finite a) ht,?_⟩
  intro F hf
  have hm := imageTest_meas a hf
  have h := congrArg (fun μ : Measure Triple => ∫⁻ g, imageTest a F g ∂μ) he
  dsimp only at h
  rw [weighted,lintegral_withDensity_eq_lintegral_mul _ volume_meas hm,
    lintegral_smul_measure,smul_eq_mul] at h
  rw [ordered_draw ha hb t hf,mul_assoc,← h,← lintegral_const_mul _ (show Measurable
    (volumeFactor * imageTest a F) from volume_meas.mul hm)]
  exact lintegral_congr fun g => test_image ha g hf

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmDisintegration -/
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
local instance bCountPalmImage : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology


open MobiusChart ModeChange
/-! Disintegrate the true zero-mode measure at the marked radial mass.
Allow any measurable joint test of the original noise and constant. -/
local instance probDis : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

variable {a : ℝ} (ha : 0 < a) (hb : a < 2)
def rescaled (x : Ω) (L : ℝ) := (x,shift a (markedMass ha hb x) L)

theorem rescaled_meas : Measurable (fun p : Ω × ℝ => rescaled ha hb p.1 p.2) :=
  measurable_fst.prodMk (measurable_const.mul
    (measurable_snd.div ((marked_meas ha hb).comp measurable_fst)).log)

theorem marginal_finite (L : ℝ) : marginal ha hb L ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    ENNReal.ofReal_ne_top

theorem marginal_pos {L : ℝ} (hL : 0 < L) : 0 < marginal ha hb L :=
  ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity : 0 < 2/a)).ne'
    (moment_positive ha hb).ne').ne' (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hL _)).ne'

theorem disintegrate_source {G : Ω × ℝ → ℝ≥0∞} (hg : Measurable G) :
    (∫⁻ p, G p ∂source (charge a)) =
      ∫⁻ L : ℝ in Ioi 0, marginal ha hb L *
        (∫⁻ x, G (rescaled ha hb x L) ∂sub_tilt ha hb) := by
  have hm : Measurable (fun p : Ω × ℝ => scaleWeight a (markedMass ha hb p.1) p.2 *
      G (rescaled ha hb p.1 p.2)) := by
    have hu : Measurable (fun p : Ω × ℝ => (markedRecord ha hb p.1,p.2)) :=
      ((markedRecord_meas ha hb).comp measurable_fst).prodMk measurable_snd
    exact ((scale_meas a).comp hu).mul (hg.comp (rescaled_meas ha hb))
  rw [source_int _ hg]
  refine Eq.trans ?_ ((lintegral_lintegral_swap (μ := Pstd)
    (f := fun x L => scaleWeight a (markedMass ha hb x) L * G (rescaled ha hb x L))
    (ν := (volume : Measure ℝ).restrict (Ioi 0)) hm.aemeasurable).trans ?_)
  · refine lintegral_congr_ae ?_
    filter_upwards [sub_finite_positive ha hb] with x hx
    have hp : 0 < markedMass ha hb x := ENNReal.toReal_pos hx.1.ne' hx.2.1.ne
    rw [show -charge a = 3*a/2-boundaryCharge a by unfold charge; ring]
    exact three_change ha hp (fun c => G (x,c))
  refine lintegral_congr fun L => ?_
  have h : Measurable (fun x => G (rescaled ha hb x L)) :=
    hg.comp ((rescaled_meas ha hb).comp measurable_prodMk_right)
  rw [sub_tilt,lintegral_withDensity_eq_lintegral_mul _ (measurable_sub_bias ha hb) h,
    ← lintegral_const_mul' _ _ (marginal_finite ha hb L)]
  refine lintegral_congr fun x => ?_
  rw [scale_factor,mul_assoc,Pi.mul_apply]


theorem image_disintegrate (g : Triple) {F : Triple × Ω → ℝ≥0∞} (hf : Measurable F) :
    imageTest a F g = ∫⁻ L : ℝ in Ioi 0, marginal ha hb L *
        (∫⁻ x, F (g,view a g (rescaled ha hb x L)) ∂sub_tilt ha hb) := by
  have hm : Measurable (fun p => F (g,view a g p)) :=
    hf.comp (measurable_const.prodMk (carried_meas a g target rays))
  exact disintegrate_source ha hb hm

theorem marked_embedding (t : Triple) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧ ∀ F : Triple × Ω → ℝ≥0∞, Measurable F →
      (∫⁻ x, sortedDraw a t (record ha hb x) F ∂Pstd) =
      c * ∫⁻ g, ∫⁻ L : ℝ in Ioi 0, marginal ha hb L *
        (∫⁻ x, F (g,view a g (rescaled ha hb x L)) ∂sub_tilt ha hb) ∂volume ∂imageHaar t := by
  obtain ⟨c,hc,ht,h⟩ := embedding ha hb t
  refine ⟨c,hc,ht,?_⟩
  intro F hf
  rw [h F hf]
  exact congrArg (c * ·) (lintegral_congr fun g => image_disintegrate ha hb g hf)

theorem unit_view (g : Triple) (x : Ω) (i : ℕ) :
    view a g (rescaled ha hb x 1) i =
      obs (MobiusChart.normalize g target (rays i)) x -
      a * Real.log ‖1-(MobiusChart.normalize g target (rays i))^3‖ -
      2/a * Real.log (markedMass ha hb x) +
      boundaryCharge a * logTerm g target (rays i) := by
  rw [view_explicit,rescaled,shift,one_div,Real.log_inv]
  ring

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmRecovery -/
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
local instance bCountPalmDisintegration : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology


/-! A Borel decoder on a conull set of observed paths. Compact subsets of
the graph supply a Borel image of full mass. No topology on the output is needed. -/
local instance probRec : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

theorem graph_part {f : Ω → Ω} (hf : Measurable f) {A : Set Ω}
    (ha : MeasurableSet A) (hp : ∀ᵐ x ∂Pstd, x ∈ A) :
    ∃ D : Set Ω, MeasurableSet D ∧ D ⊆ f '' A ∧ ∀ᵐ x ∂Pstd, f x ∈ D := by
  let h := fun x => (x,f x)
  have hm : Measurable h := measurable_id.prodMk hf
  let μ := (Pstd).map h
  let S := {p : Ω × Ω | p.1 ∈ A ∧ f p.1 = p.2}
  have hs : MeasurableSet S := (measurable_fst ha).inter
    (measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd)
  obtain ⟨u,_,hu,hl⟩ := exists_seq_strictAnti_tendsto' (show (0:ℝ≥0∞) < 1 from zero_lt_one)
  choose K hK hc he using fun n =>
    hs.exists_isCompact_diff_lt (measure_ne_top μ _) (hu n).1.ne'
  let D := ⋃ n, Prod.snd '' K n
  have hd : MeasurableSet D := MeasurableSet.iUnion fun n =>
    ((hc n).image continuous_snd).measurableSet
  refine ⟨D,hd,?_,?_⟩
  · intro v hv
    obtain ⟨n,p,hk,rfl⟩ := mem_iUnion.mp hv
    exact ⟨p.1,(hK n hk).1,(hK n hk).2⟩
  have hz : μ (S \ Prod.snd ⁻¹' D) = 0 := by
    apply nonpos_iff_eq_zero.mp
    refine ge_of_tendsto hl (Eventually.of_forall fun n => ?_)
    refine le_trans (measure_mono ?_) (he n).le
    exact fun p hp => ⟨hp.1,fun hk => hp.2 (mem_iUnion.mpr ⟨n,p,hk,rfl⟩)⟩
  have he' : ∀ᵐ p ∂μ, p ∉ S \ Prod.snd ⁻¹' D := measure_eq_zero_iff_ae_notMem.mp hz
  filter_upwards [hp,ae_of_ae_map hm.aemeasurable he'] with x hx hx'
  exact by_contra fun hn => hx' ⟨⟨hx,rfl⟩,hn⟩

theorem decode {Z : Type*} [MeasurableSpace Z] [Nonempty Z]
    {f : Ω → Ω} {X : Ω → Z} {A : Set Ω} (hf : Measurable f) (hx : Measurable X)
    (ha : MeasurableSet A) (hp : ∀ᵐ x ∂Pstd, x ∈ A)
    (hc : ∀ x ∈ A, ∀ y ∈ A, f x = f y → X x = X y) :
    ∃ J : Ω → Z, Measurable J ∧ ∀ᵐ x ∂Pstd, J (f x) = X x := by
  classical
  obtain ⟨D,hd,hi,hm⟩ := graph_part hf ha hp
  let z₀ := Classical.arbitrary Z
  let J := fun v => if h : v ∈ D then X (hi h).choose else z₀
  have hj (x) (h : x ∈ A) (h' : f x ∈ D) : J (f x) = X x := by
    rw [show J (f x) = _ from dif_pos h']
    exact hc _ (hi h').choose_spec.1 x h (hi h').choose_spec.2
  refine ⟨J,?_,?_⟩
  · intro s hs
    have hdj : Disjoint (f '' (A ∩ X ⁻¹' s)) (f '' (A ∩ (X ⁻¹' s)ᶜ)) := by
      rw [disjoint_left]
      rintro _ ⟨x,⟨hx',h₁⟩,rfl⟩ ⟨y,⟨hy',h₂⟩,he⟩
      exact h₂ ((hc _ hx' _ hy' he.symm) ▸ (show X x ∈ s from h₁) : X y ∈ s)
    obtain ⟨U,hu,hd',hm'⟩ := ((ha.inter (hx hs)).analyticSet_image hf).measurablySeparable
      ((ha.inter (hx hs).compl).analyticSet_image hf) hdj
    have he : J ⁻¹' s = (D ∩ U) ∪ (Dᶜ ∩ {v : Ω | z₀ ∈ s}) := by
      ext v
      by_cases hv : v ∈ D
      · obtain ⟨x,hx',rfl⟩ := hi hv
        simp only [mem_preimage,hj x hx' hv,mem_union,mem_inter_iff,mem_compl_iff,hv,
          not_true_eq_false,false_and,or_false,true_and]
        exact ⟨fun h => hu ⟨x,⟨hx',h⟩,rfl⟩,fun h => by_contra fun hn =>
          disjoint_left.mp hd' ⟨x,⟨hx',hn⟩,rfl⟩ h⟩
      · simp [J,hv]
    rw [he]
    exact (hd.inter hm').union (hd.compl.inter (by by_cases h : z₀ ∈ s <;> simp [h]))
  filter_upwards [hp,hm] with x hx' hx'' using hj x hx' hx''

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmDecoder -/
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
local instance bCountPalmRecovery : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology


open RadialMeasure TopologicalSpace
local instance pointDec : Nonempty B := ⟨unitMark⟩
local instance compactDec : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
/-! The observed radial measure is determined measurably by the field readings.
The decoder also respects addition of every constant. -/
def observe (x : Ω) (i : ℕ) := obs (rays i) x
theorem observe_meas : Measurable observe :=
  measurable_pi_lambda _ fun _ => obs_meas _

theorem observed_cutoff (a : ℝ) {x y : Ω} (hx : x ∉ exceptional) (hy : y ∉ exceptional)
    (he : observe x = observe y) (n : ℕ) :
    cutoff a (radiusAt n) ⟨r_nonneg n,r_lt n⟩ x =
      cutoff a (radiusAt n) ⟨r_nonneg n,r_lt n⟩ y := by
  have hr : radiusAt n ∈ Ico (0:ℝ) 1 := ⟨r_nonneg n,r_lt n⟩
  have h : radial (radiusAt n) x = radial (radiusAt n) y := by
    apply (denseRange_denseSeq B).equalizer (radial_continuous hr x) (radial_continuous hr y)
    funext k
    simp only [Function.comp_apply,radial_eq hx hr,radial_eq hy hr]
    have h' := congrFun he (Nat.pair n k)
    simp only [observe,rays,allRays,Nat.unpair_pair] at h'
    rw [obs_eq hx (pt_lt _ _),obs_eq hy (pt_lt _ _)] at h'
    exact h'
  apply Subtype.ext
  change mCircle.withDensity (fun v => ENNReal.ofReal (W a (radiusAt n) x v)) =
    mCircle.withDensity (fun v => ENNReal.ofReal (W a (radiusAt n) y v))
  simp only [W,h]

variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

theorem observed_limit :
    ∃ J : Ω → FiniteMeasure B, Measurable J ∧
      ∀ᵐ x ∂Pstd, J (observe x) = sub_limit ha hb x := by
  obtain ⟨k,_,hk⟩ := sub_converges ha hb radiusAt (fun n => ⟨r_nonneg n,r_lt n⟩)
    radius_limit id strictMono_id
  let good := fun x => x ∉ exceptional ∧ recover a k x (sub_limit ha hb x)
  have hg : ∀ᵐ x ∂Pstd, good x := regular_ae.and hk
  obtain ⟨N,hN,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hg)
  have h (x) (hx : x ∉ N) : good x := by_contra fun hn => hx (hN hn)
  refine decode observe_meas (sub_measurable_limit ha hb) hm.compl
    (measure_eq_zero_iff_ae_notMem.mp hz) ?_
  intro x hx y hy he
  obtain ⟨hx',h₁⟩ := h x hx
  obtain ⟨hy',h₂⟩ := h y hy
  exact tendsto_nhds_unique (h₁.congr' (Eventually.of_forall fun i =>
    observed_cutoff a hx' hy' he (k i))) h₂

def recenter (v : Ω) (i : ℕ) := v i - v 0

def lengthOf (v : Ω) : Measure B :=
  stretch a (v 0) • ((observed_limit ha hb).choose (recenter v) : Measure B)

theorem lengthOf_meas : Measurable (lengthOf ha hb) := by
  have hm : Measurable recenter :=
    measurable_pi_lambda _ fun i => (measurable_pi_apply i).sub (measurable_pi_apply 0)
  have hj : Measurable (fun v => ((observed_limit ha hb).choose (recenter v) : Measure B)) :=
    measurable_subtype_coe.comp ((observed_limit ha hb).choose_spec.1.comp hm)
  apply Measure.measurable_of_measurable_coe
  intro s hs
  exact ((measurable_const.mul (measurable_pi_apply 0)).exp.ennreal_ofReal).mul
    ((Measure.measurable_coe hs).comp hj)

theorem lengthOf_add (v : Ω) (c : ℝ) :
    lengthOf ha hb (fun i => v i + c) = stretch a c • lengthOf ha hb v := by
  have he : recenter (fun i => v i + c) = recenter v := by
    funext i
    exact add_sub_add_right_eq_sub _ _ _
  have hs : stretch a (v 0 + c) = stretch a c * stretch a (v 0) := by
    rw [stretch,stretch,stretch,add_comm,mul_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]
  unfold lengthOf
  rw [he,hs,mul_smul]

theorem lengthOf_exact : ∀ᵐ x ∂Pstd, ∀ c : ℝ,
    lengthOf ha hb (move a c (record ha hb x)).1 = (move a c (record ha hb x)).2 := by
  filter_upwards [regular_ae,(observed_limit ha hb).choose_spec.2] with x hx hj c
  have h₀ : observe x 0 = 0 := by
    rw [observe,rays_zero,obs_eq hx (by simp),field_zero]
  have he : recenter (observe x) = observe x := by funext i; simp [recenter,h₀]
  change lengthOf ha hb (fun i => observe x i + c) = stretch a c • (sub_limit ha hb x : Measure B)
  rw [lengthOf_add,lengthOf,he,hj,h₀]
  simp [stretch]

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJointLaw -/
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
local instance bCountPalmDecoder : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology


open MobiusChart ModeChange PerimeterDraw CriticalLocalization
/-! Joint marked embedding with length recovered from the embedded observations.
Identification with the pushforward of the target length is a separate step. -/
variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

def attach (v : Ω) : R := (v,lengthOf ha hb v)
theorem attach_meas : Measurable (attach ha hb) := measurable_id.prodMk (lengthOf_meas ha hb)

def jointDraw (a : ℝ) (t : Triple) (p : R) (F : Triple × R → ℝ≥0∞) :=
  draw a p (fun w => F (cyclic t (w.1,w.2.1,w.2.2.1),w.2.2.2))

def liftTest (F : Triple × R → ℝ≥0∞) (w : Triple × Ω) :=
  F (w.1,attach ha hb w.2)

theorem lift_meas {F : Triple × R → ℝ≥0∞} (hf : Measurable F) :
    Measurable (liftTest ha hb F) :=
  hf.comp (measurable_fst.prodMk ((attach_meas ha hb).comp measurable_snd))

theorem restore_draw (t : Triple) (F : Triple × R → ℝ≥0∞) :
    (∫⁻ x, jointDraw a t (record ha hb x) F ∂Pstd) =
      ∫⁻ x, sortedDraw a t (record ha hb x) (liftTest ha hb F) ∂Pstd := by
  apply lintegral_congr_ae
  filter_upwards [lengthOf_exact ha hb] with x hx
  have he (c : ℝ) : attach ha hb (move a c (record ha hb x)).1 = move a c (record ha hb x) :=
    Prod.ext rfl (hx c)
  simp only [jointDraw,draw,sortedDraw,liftTest,he]

def embedded (g : Triple) (x : Ω) (L : ℝ) : R :=
  attach ha hb (view a g (rescaled ha hb x L))

theorem radial_joint (t : Triple) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧ ∀ F : Triple × R → ℝ≥0∞, Measurable F →
      (∫⁻ x, jointDraw a t (record ha hb x) F ∂Pstd) =
      c * ∫⁻ g, ∫⁻ L : ℝ in Ioi 0, marginal ha hb L *
        (∫⁻ x, F (g,embedded ha hb g x L) ∂sub_tilt ha hb) ∂volume ∂imageHaar t := by
  obtain ⟨c,hc,ht,h⟩ := marked_embedding ha hb t
  refine ⟨c,hc,ht,?_⟩
  intro F hf
  rw [restore_draw ha hb]
  exact h _ (lift_meas ha hb hf)

include ha in
theorem exact_scale {L : ℝ} (hL : 0 < L) :
    stretch a (2/a * Real.log L) = ENNReal.ofReal L := by
  rw [stretch,← mul_assoc,show a/2 * (2/a) = 1 by field_simp,one_mul,Real.exp_log hL]

theorem view_scale (g : Triple) (x : Ω) {L : ℝ} (hL : 0 < L) (hn : markedMass ha hb x ≠ 0) :
    view a g (rescaled ha hb x L) =
      fun i => view a g (rescaled ha hb x 1) i + 2/a * Real.log L := by
  funext i
  simp only [view_explicit,rescaled,shift,one_div,Real.log_inv]
  rw [Real.log_div hL.ne' hn]
  ring

theorem embedded_scale (g : Triple) {L : ℝ} (hL : 0 < L) :
    ∀ᵐ x ∂sub_tilt ha hb,
      (embedded ha hb g x L).2 = ENNReal.ofReal L • (embedded ha hb g x 1).2 := by
  rw [sub_tilt_equivalent ha hb]
  filter_upwards [sub_finite_positive ha hb] with x hx
  have hn : 0 < markedMass ha hb x := ENNReal.toReal_pos hx.1.ne' hx.2.1.ne
  simp only [embedded,attach,view_scale ha hb g x hL hn.ne',lengthOf_add,exact_scale ha hL]

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmGraph -/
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
local instance bCountPalmJointLaw : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology


open MobiusChart PerimeterDraw CriticalLocalization
local instance probGraph : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
/-! The reconstruction graph under three boundary insertions. -/
theorem density_map {X : Type*} [MeasurableSpace X] {M : X → FiniteMeasure B}
    (hm : Measurable M) {f : X × B → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun x => (M x : Measure B).withDensity (fun z => f (x,z))) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have h := integrate_meas (show Measurable (fun x => (M x : Measure B)) from
    measurable_subtype_coe.comp hm) (hf.indicator (measurable_snd hs))
  have he (x : X) : ((M x : Measure B).withDensity (fun z => f (x,z))) s =
      ∫⁻ z, (Prod.snd ⁻¹' s).indicator f (x,z) ∂finPart (M x : Measure B) := by
    rw [finPart_eq,withDensity_apply _ hs,← lintegral_indicator hs]
    exact lintegral_congr fun z => by by_cases hz : z ∈ s <;> simp [hz]
  simp_rw [he]
  exact h

theorem first_meas {X : Type*} [MeasurableSpace X] (a : ℝ)
    {w : X → B} {Y : X → R} (hw : Measurable w) (hy : Measurable (fun x => (Y x).1)) :
    Measurable (fun x => (push a (w x) (Y x)).1) :=
  measurable_snd.comp ((addRoot_meas a).comp (hw.prodMk hy))

def labelledPush (a : ℝ) (w : Points) (p : R) :=
  triplePush a w.1 w.2.1 w.2.2 p

variable {a : ℝ} (ha : 0 < a) (hb : a < 2)
set_option maxHeartbeats 100000 in
theorem push_joint : Measurable (fun p : Points × Ω =>
    labelledPush a p.1 (record ha hb p.2)) := by
  have h₁ : Measurable (fun p : Points × Ω =>
      (labelledPush a p.1 (record ha hb p.2)).1) := by
    unfold labelledPush triplePush
    apply first_meas a measurable_fst.fst
    apply first_meas a measurable_fst.snd.fst
    apply first_meas a measurable_fst.snd.snd
    exact measurable_fst.comp ((record_meas ha hb).comp measurable_snd)
  have h₂ : Measurable (fun p : Points × Ω =>
      (labelledPush a p.1 (record ha hb p.2)).2) := by
    unfold labelledPush
    simp_rw [product_density]
    have hm : Measurable (fun p : Points × Ω => sub_limit ha hb p.2) :=
      (sub_measurable_limit ha hb).comp measurable_snd
    have hf : Measurable (fun p : (Points × Ω) × B =>
        ENNReal.ofReal (product a p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2)) :=
      (((measurable_kernel a 1).comp (measurable_fst.fst.fst.prodMk measurable_snd)).mul
        (((measurable_kernel a 1).comp (measurable_fst.fst.snd.fst.prodMk measurable_snd)).mul
        ((measurable_kernel a 1).comp (measurable_fst.fst.snd.snd.prodMk measurable_snd)))).ennreal_ofReal
    have hh := density_map hm hf
    dsimp only at hh
    simp only [record]
    exact hh
  exact h₁.prodMk h₂

theorem finite_decoded (v : Ω) : IsFiniteMeasure (lengthOf ha hb v) := by
  unfold lengthOf
  constructor
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

def graph := {p : R | p.2 = lengthOf ha hb p.1}

theorem graph_meas : MeasurableSet (graph ha hb) :=
  UnmodifiedBoundary.measurable_graph _ (lengthOf_meas ha hb) (finite_decoded ha hb)

def failure (p : R) := (graph ha hb)ᶜ.indicator (1 : R → ℝ≥0∞) p

theorem failure_meas : Measurable (failure ha hb) :=
  (show Measurable (1 : R → ℝ≥0∞) from measurable_const).indicator (graph_meas ha hb).compl

theorem failure_zero (p : R) : failure ha hb p = 0 ↔ p.2 = lengthOf ha hb p.1 := by
  by_cases h : p ∈ graph ha hb
  · exact iff_of_true (indicator_of_notMem (notMem_compl_iff.mpr h) _) h
  have h' : p.2 ≠ lengthOf ha hb p.1 := h
  simp [failure,h,h']

def discrepancy (w : Points) :=
  interaction a w.1 w.2.1 w.2.2 *
    ∫⁻ x, failure ha hb (labelledPush a w (record ha hb x)) ∂Pstd

theorem discrepancy_meas : Measurable (discrepancy ha hb) := by
  have hi : Measurable (fun w : Points => interaction a w.1 w.2.1 w.2.2) :=
    ((((measurable_kernel a 1).comp (measurable_fst.prodMk measurable_snd.fst)).ennreal_ofReal).mul
      ((measurable_kernel a 1).comp (measurable_fst.prodMk measurable_snd.snd)).ennreal_ofReal).mul
      ((measurable_kernel a 1).comp (measurable_snd.fst.prodMk measurable_snd.snd)).ennreal_ofReal
  exact hi.mul ((failure_meas ha hb).comp (push_joint ha hb)).lintegral_prod_right'

theorem record_ok : ∀ᵐ x ∂Pstd, failure ha hb (record ha hb x) = 0 := by
  filter_upwards [lengthOf_exact ha hb] with x hx
  have he : move a 0 (record ha hb x) = record ha hb x := by
    simp [move,stretch]
  have h := hx 0
  rw [he] at h
  exact (failure_zero ha hb _).mpr h.symm

theorem discrepancy_zero : (∫⁻ w, discrepancy ha hb w ∂positions) = 0 := by
  have hf : Measurable (fun w : B × B × B × R => failure ha hb w.2.2.2) :=
    (failure_meas ha hb).comp measurable_snd.snd.snd
  rw [positions_int (discrepancy_meas ha hb)]
  refine (three ha hb hf).symm.trans ?_
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [record_ok ha hb] with x hx
  simp only [hx,lintegral_zero,Pi.zero_apply]


theorem failure_null {P : Ω → R} (hm : Measurable P) {k : ℝ≥0∞} (hk : k ≠ 0)
    (hz : k * (∫⁻ x, failure ha hb (P x) ∂Pstd) = 0) :
    ∀ᵐ x ∂Pstd, (P x).2 = lengthOf ha hb (P x).1 := by
  have hf : Measurable (fun x => failure ha hb (P x)) := (failure_meas ha hb).comp hm
  filter_upwards [(lintegral_eq_zero_iff hf).mp ((mul_eq_zero.mp hz).resolve_left hk)]
    with x hx using (failure_zero ha hb _).mp hx

set_option maxHeartbeats 90000 in
theorem inserted_recovery : ∀ᵐ w ∂positions, ∀ᵐ x ∂Pstd,
    (labelledPush a w (record ha hb x)).2 =
      lengthOf ha hb (labelledPush a w (record ha hb x)).1 := by
  filter_upwards [(lintegral_eq_zero_iff (discrepancy_meas ha hb)).mp
    (discrepancy_zero ha hb)] with w hw
  have hn : interaction a w.1 w.2.1 w.2.2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (factor_pos _ _ _).ne' (factor_pos _ _ _).ne') (factor_pos _ _ _).ne'
  have hm : Measurable (fun x => labelledPush a w (record ha hb x)) :=
    (push_meas a w.1).comp ((push_meas a w.2.1).comp ((push_meas a w.2.2).comp (record_meas ha hb)))
  unfold discrepancy at hw
  exact failure_null ha hb hm hn hw

end DiskDet.TripleAction.Palm

end
end
