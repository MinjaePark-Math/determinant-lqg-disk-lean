import DiskDet.PalmSampling
import DiskDet.FullDiskEmbedding
import DiskDet.InverseMarkHaar
import DiskDet.CircleProcessLaw
import DiskDet.DiskChartGroup
import DiskDet.FreeField

/-! ## PalmChart -/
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
local instance bCountPalmSampling : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology


open MobiusChart Metric
/-! Chords under the actual chart map, including boundary evaluations. -/
def fractional (a b c d z : ℂ) := (a*z+b)/(c*z+d)

theorem fractional_deriv {a b c d z : ℂ} (hz : c*z+d ≠ 0) :
    deriv (fractional a b c d) z = (a*d-b*c)/(c*z+d)^2 := by
  have h := ((((hasDerivAt_id' z).const_mul a).add_const b).div
    (((hasDerivAt_id' z).const_mul c).add_const d) hz).deriv
  convert h using 1
  ring

theorem fractional_chord {a b c d z w : ℂ} (hz : c*z+d ≠ 0) (hw : c*w+d ≠ 0) :
    (fractional a b c d z - fractional a b c d w)^2 =
    deriv (fractional a b c d) z * deriv (fractional a b c d) w * (z-w)^2 := by
  rw [fractional_deriv hz,fractional_deriv hw]
  unfold fractional
  rw [div_sub_div _ _ hz hw,div_pow,mul_pow,div_mul_div_comm,div_mul_eq_mul_div]
  congr 1
  ring

theorem chart_form (t g : Triple) : ∃ a b c d : ℂ,
    MobiusChart.normalize t g = fractional a b c d ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → c*z+d ≠ 0 := by
  let k : ℂ := (scale t g : ℂ) * Complex.I
  let s : ℂ := (MobiusChart.shift t g : ℂ)
  let c := k - s - Complex.I
  let d := (k+s+Complex.I) * pole t
  have hd (z : ℂ) : c*z+d = den (pole t) (scale t g) (MobiusChart.shift t g) z := by
    unfold c d k s den mid
    ring
  refine ⟨pole g * (k-s+Complex.I),pole g * (k+s-Complex.I) * pole t,c,d,?_,?_⟩
  · funext z
    rw [fractional,hd,MobiusChart.normalize,MobiusChart.diskMap]
    congr 1
    unfold k s num mid
    ring
  intro z hz
  rw [hd]
  have h (r : Triple) : 0 < MobiusChart.gap r := sub_pos.mpr r.property.2.2.2.2.2
  exact den_ne_on_closed_disk t.property.1 (div_pos (h g) (h t)) hz

theorem log_chord (t g : Triple) {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hn : z ≠ w) :
    Real.log ‖MobiusChart.normalize t g z - MobiusChart.normalize t g w‖ =
      Real.log ‖z - w‖ + (logTerm t g z + logTerm t g w)/2 := by
  have he : (MobiusChart.normalize t g z - MobiusChart.normalize t g w)^2 =
      deriv (MobiusChart.normalize t g) z * deriv (MobiusChart.normalize t g) w * (z-w)^2 := by
    obtain ⟨a,b,c,d,hf,hd⟩ := chart_form t g
    rw [hf]
    exact fractional_chord (hd z hz) (hd w hw)
  have h := congrArg (fun v : ℂ => Real.log ‖v‖) he
  have h₁ := norm_ne_zero_iff.mpr (deriv_closed_ne_zero t g (mem_closedBall_zero_iff.mpr hz))
  have h₂ := norm_ne_zero_iff.mpr (deriv_closed_ne_zero t g (mem_closedBall_zero_iff.mpr hw))
  simp only [norm_pow,norm_mul,Real.log_mul (mul_ne_zero h₁ h₂)
    (pow_ne_zero 2 (norm_sub_pos_iff.mpr hn).ne'),Real.log_mul h₁ h₂,Real.log_pow] at h
  norm_num at h
  unfold logTerm
  linarith

end DiskDet.TripleAction.Palm

end
end

/-! ## HarmonicPathLaw -/
section
/-! # The joint law of interior harmonic observations under the Weyl action -/
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open MobiusChart CriticalLocalization Sobolev HarmonicMass HarmonicKernel TwoCharge
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1

theorem normal_form (t g : Triple) :
    ∃ u a, ‖u‖ = 1 ∧ ‖a‖ < 1 ∧ EqOn (normalize t g) (automorphism u a) D := by
  let a := normalize g t 0
  have ha : ‖a‖ < 1 := mem_ball_zero_iff.mp (auto_map g t (mem_ball_self one_pos))
  obtain ⟨p,hp⟩ := translation t (show ‖-a‖ < 1 by rwa [norm_neg])
  have ha' : normalize t p a = 0 := by
    rw [← hp a ha.le]
    simp [UniformEmbedding.diskMap]
  have hp' : normalize p t 0 = a :=
    (congrArg (normalize p t) ha').symm.trans (normalize_inverse t p ha.le)
  have hi : LeftInvOn (normalize t p ∘ normalize g t) (normalize t g ∘ normalize p t) D := by
    intro z hz
    simp only [Function.comp_apply,normalize_inverse t g (mem_ball_zero_iff.mp (auto_map p t hz)).le,
      normalize_inverse p t (mem_ball_zero_iff.mp hz).le]
  obtain ⟨u,hu,he⟩ := fixing_zero
    ((differentiableOn_normalize t g).comp (differentiableOn_normalize p t) (auto_map p t))
    ((differentiableOn_normalize t p).comp (differentiableOn_normalize g t) (auto_map g t))
    ((auto_map t g).comp (auto_map p t)) ((auto_map t p).comp (auto_map g t)) hi
    (by rw [Function.comp_apply,hp']; exact normalize_inverse g t (by simp))
  refine ⟨u,a,hu,ha,?_⟩
  intro z hz
  have e := he (auto_map t p hz)
  simp only [Function.comp_apply,normalize_inverse t p (mem_ball_zero_iff.mp hz).le] at e
  rw [e,← hp z (mem_ball_zero_iff.mp hz).le,mul_comm]
  simp [UniformEmbedding.diskMap,automorphism,sub_eq_add_neg]

abbrev HarmonicSample := (ℕ → ℝ) × ℝ
def harmonicSource (q : ℝ) : Measure HarmonicSample := (Pstd).prod (constantLaw q)
def plainH (q : ℝ) (p : HarmonicSample) (z : ℂ) := field p.1 z / q + p.2
def movedH (t g : Triple) (q : ℝ) (p : HarmonicSample) (z : ℂ) :=
  plainH q p (normalize t g z) + logTerm t g z

theorem harmonic_finite (t g : Triple) {q : ℝ} (hq : 0 < q)
    {ι : Type*} [Fintype ι] (z : ι → ℂ) (hz : ∀ i, z i ∈ D) :
    (harmonicSource q).map (fun p i => movedH t g q p (z i)) =
      (harmonicSource q).map (fun p i => plainH q p (z i)) := by
  obtain ⟨u,a,hu,ha,h⟩ := normal_form t g
  refine Eq.trans ?_ (transport_infinite hu ha z (fun i => mem_ball_zero_iff.mp (hz i)) hq)
  congr 1
  funext p i
  have e : normalize t g =ᶠ[𝓝 (z i)] automorphism u a :=
    h.eventuallyEq_of_mem (isOpen_ball.mem_nhds (hz i))
  rw [movedH,plainH,logTerm,e.deriv_eq,h (hz i)]

local instance prob_path : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance finite_constant (q : ℝ) : SigmaFinite (constantLaw q) := by
  unfold constantLaw
  infer_instance

def pointSeq (z : ℕ → ℂ) (F : HarmonicSample → ℂ → ℝ) (p : HarmonicSample) (i : ℕ) :=
  F p (z i)

theorem plain_meas {z : ℕ → ℂ} (hz : ∀ i, z i ∈ D) (q : ℝ) :
    AEMeasurable (pointSeq z (plainH q)) (harmonicSource q) := by
  apply aemeasurable_pi_lambda
  intro i
  exact (((point_memLp (mem_ball_zero_iff.mp (hz i))).aemeasurable.comp_quasiMeasurePreserving
    Measure.quasiMeasurePreserving_fst).div_const q).add measurable_snd.aemeasurable

theorem moved_meas (t g : Triple) {z : ℕ → ℂ} (hz : ∀ i, z i ∈ D) (q : ℝ) :
    AEMeasurable (pointSeq z (movedH t g q)) (harmonicSource q) := by
  have h := plain_meas (z := normalize t g ∘ z) (fun i => auto_map t g (hz i)) q
  exact aemeasurable_pi_lambda _ fun i =>
    ((measurable_pi_apply i).comp_aemeasurable h).add_const _

theorem harmonic_path_law (t g : Triple) {q : ℝ} (hq : 0 < q) {z : ℕ → ℂ}
    (hz : ∀ i, z i ∈ D) (h0 : z 0 = 0) :
    (harmonicSource q).map (pointSeq z (plainH q)) =
    (harmonicSource q).map (pointSeq z (movedH t g q)) := by
  apply sequence_ext
  · intro I
    have hm : Measurable (I.restrict (π := fun _ => ℝ)) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply _
    rw [hm.aemeasurable.map_map_of_aemeasurable (plain_meas hz q),
      hm.aemeasurable.map_map_of_aemeasurable (moved_meas t g hz q)]
    exact (harmonic_finite t g hq (fun i : I => z i) (fun i => hz i)).symm
  · intro n
    rw [Measure.map_apply_of_aemeasurable (plain_meas hz q)
      (measurableSet_le (measurable_pi_apply 0).abs measurable_const)]
    have e : pointSeq z (plainH q) ⁻¹' {x | |x 0| ≤ n} =
        (univ : Set (ℕ → ℝ)) ×ˢ Icc (-(n:ℝ)) n := by
      ext x
      simp [pointSeq,plainH,h0,field_zero,abs_le]
    rw [e,harmonicSource,Measure.prod_prod,measure_univ,one_mul]
    exact (constant_finite q n).ne
end DiskDet.TripleAction

end
end

/-! ## PalmZeroMode -/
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
local instance bCountPalmChart : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology


open FullField HalfPlane
/-! The effective charge after three insertions may have either sign or vanish.
Use the additive field coordinate throughout, without dividing by this charge. -/

def source (q : ℝ) := (Pstd).prod (constantMeasure q)

theorem translate (q b : ℝ) :
    (constantMeasure q).map (fun c => c + b) =
      ENNReal.ofReal (Real.exp (q*b)) • constantMeasure q := by
  let t := fun c : ℝ => c + b
  have hm : Measurable t := by unfold t; fun_prop
  have he : (volume : Measure ℝ).map t = volume :=
    (measurePreserving_add_right volume _).map_eq
  let f := fun c : ℝ => ENNReal.ofReal (Real.exp (-q*c))
  let a := ENNReal.ofReal (Real.exp (q*b))
  have hf : Measurable f := by unfold f; fun_prop
  have hprod : (fun u => a * f u) ∘ t = f := by
    funext u
    simp only [Function.comp_apply,a,f,t,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    congr 2
    ring
  have hd := SequenceLaw.map_density_comp volume hm
    (show Measurable (fun u => a * f u) from measurable_const.mul hf)
  rw [he,hprod] at hd
  change (volume.withDensity f).map t = a • volume.withDensity f
  rw [← hd]
  ext s hs
  rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hs, withDensity_apply _ hs,
    lintegral_const_mul _ hf]

theorem translated_source (q b : ℝ) :
    (source q).map (fun p => (p.1,p.2 + b)) =
      ENNReal.ofReal (Real.exp (q*b)) • source q := by
  have h := Measure.map_prod_map Pstd (constantMeasure q) measurable_id
    (show Measurable (fun c : ℝ => c + b) by fun_prop)
  rw [Measure.map_id,translate,Measure.prod_smul_right] at h
  exact h.symm

theorem tilted_source {Y : Ω → ℝ} (hY : Measurable Y) (q V : ℝ) :
    (source q).map (fun p => (p.1,p.2 + (Y p.1 - q*V/2))) =
      ((Pstd).withDensity (tilt q V ∘ Y)).prod (constantMeasure q) := by
  let T := fun p : Ω × ℝ => (p.1,p.2 + (Y p.1 - q*V/2))
  have hm : Measurable T := by unfold T; fun_prop
  have hf : Measurable (tilt q V ∘ Y) := by unfold tilt; fun_prop
  ext s hs
  have hg : Measurable (fun x : Ω => constantMeasure q (Prod.mk x ⁻¹' s)) :=
    measurable_measure_prodMk_left hs
  rw [source,Measure.map_apply hm hs,Measure.prod_apply (hm hs), Measure.prod_apply hs,
      lintegral_withDensity_eq_lintegral_mul _ hf hg]
  apply lintegral_congr
  intro x
  have he := congrArg (fun ν : Measure ℝ => ν (Prod.mk x ⁻¹' s))
    (translate q (Y x - q*V/2))
  dsimp only at he
  rw [Measure.map_apply (by fun_prop) (measurable_prodMk_left hs),Measure.smul_apply,
    smul_eq_mul,show q*(Y x - q*V/2) = q*Y x - q^2*V/2 by ring] at he
  exact he

variable {ι : Type*} [Fintype ι]
local instance probZero : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

theorem cancel_mode {X : Ω → ι → ℝ} {Y : Ω → ℝ} {d : ι → ℝ} {V : ℝ}
    (hx : Measurable X) (hy : Measurable Y)
    (hg : GaussianPair Pstd X Y d V) (q : ℝ) :
    (source q).map (fun p i => X p.1 i + Y p.1 + p.2 + q*(d i - V/2)) =
    (source q).map (fun p i => X p.1 i + p.2) := by
  let U := fun x => X x + q • d
  let W := fun p : (ι → ℝ) × ℝ => fun i => p.1 i + p.2
  have hu : Measurable U := hx.add measurable_const
  have hw : Measurable W := by unfold W; fun_prop
  have h := congrArg (fun μ : Measure (ι → ℝ) => μ.prod (constantMeasure q))
    (cancel_shift hg hx hy q)
  dsimp only at h
  have h₁ := Measure.map_prod_map ((Pstd).withDensity (tilt q V ∘ Y)) (constantMeasure q)
    hu measurable_id
  have h₂ := Measure.map_prod_map Pstd (constantMeasure q) hx measurable_id
  rw [Measure.map_id] at h₁ h₂
  change (((Pstd).withDensity (tilt q V ∘ Y)).map U).prod (constantMeasure q) = _ at h
  rw [h₁,h₂,← tilted_source hy q V,Measure.map_map (hu.prodMap measurable_id)
    (by fun_prop)] at h
  have he := congrArg (fun μ => Measure.map W μ) h
  dsimp only at he
  rw [Measure.map_map hw ((hu.prodMap measurable_id).comp (by fun_prop)),
      Measure.map_map hw (hx.prodMap measurable_id)] at he
  refine Eq.trans (Measure.map_congr ?_) he
  filter_upwards with p
  funext i
  change _ = (X p.1 i + q*d i) + (p.2 + (Y p.1 - q*V/2))
  ring

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCovariance -/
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
local instance bCountPalmZeroMode : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology


open HarmonicKernel RadialMeasure MobiusChart Metric FullField
local instance probCov : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
/-! Effective-charge covariance for arbitrary real charge on any countable
family of probes containing the origin as its first probe. -/
variable {ι : Type*}

def plain (z : ι → ℂ) (p : Ω × ℝ) (i : ι) := obs (z i) p.1 + p.2
def pulled (t g : Triple) (q : ℝ) (z : ι → ℂ) (p : Ω × ℝ) (i : ι) :=
  obs (MobiusChart.normalize t g (z i)) p.1 + p.2 + q * logTerm t g (z i)

theorem plain_measurable [Countable ι] (z : ι → ℂ) : Measurable (plain z) :=
  measurable_pi_lambda _ fun _ => ((obs_meas _).comp measurable_fst).add measurable_snd

theorem pulled_measurable [Countable ι] (t g : Triple) (q : ℝ) (z : ι → ℂ) :
    Measurable (pulled t g q z) :=
  measurable_pi_lambda _ fun _ =>
    (((obs_meas _).comp measurable_fst).add measurable_snd).add measurable_const

theorem finite_cov [Fintype ι] (t g : Triple) (q : ℝ) (z : ι → ℂ)
    (hz : ∀ i, ‖z i‖ < 1) :
    (source q).map (pulled t g q z) = (source q).map (plain z) := by
  obtain ⟨u,b,hu,hb,he⟩ := normal_form t g
  let ψ := automorphism u b
  let Y := obs (ψ 0)
  let X := fun x i => obs (ψ (z i)) x - Y x
  let Z := fun x i => obs (z i) x
  have hy : Measurable Y := obs_meas _
  have hx : Measurable X := measurable_pi_lambda _ fun _ => (obs_meas _).sub hy
  have hz' : Measurable Z := measurable_pi_lambda _ fun _ => obs_meas _
  have h₀ : ‖ψ 0‖ < 1 := automorphism_interior hu hb (by simp)
  have h₁ (i) : ‖ψ (z i)‖ < 1 := automorphism_interior hu hb (hz i)
  have hX : X =ᵐ[Pstd] (fun x i => pullback u b x (z i)) := by
    filter_upwards [regular_ae] with x h
    funext i
    exact congrArg₂ (· - ·) (obs_eq h (h₁ i)) (obs_eq h h₀)
  have hY : Y =ᵐ[Pstd] (fun x => field x (ψ 0)) := by
    filter_upwards [regular_ae] with x h using obs_eq h h₀
  have hg : HalfPlane.GaussianPair Pstd X Y (fun i => K (z i) b) (K b b) := by
    intro L
    obtain ⟨U,h⟩ := gaussian_transport hu hb z hz L
    refine ⟨U,fun v s => ?_⟩
    obtain ⟨r,hr,hv⟩ := h v s
    refine ⟨r,Eq.trans (Measure.map_congr ?_) hr,hv⟩
    filter_upwards [hX,hY] with x h₁' h₂'
    rw [h₁',h₂']
  have hXZ : (Pstd).map X = (Pstd).map Z := by
    rw [Measure.map_congr hX,pullback_law hu hb z hz]
    apply Measure.map_congr
    filter_upwards [regular_ae] with x h
    exact funext fun i => (obs_eq h (hz i)).symm
  refine Eq.trans (Measure.map_congr ?_) ((cancel_mode hx hy hg q).trans ?_)
  · filter_upwards with p
    funext i
    have h : MobiusChart.normalize t g =ᶠ[𝓝 (z i)] ψ :=
      he.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hz i)))
    rw [pulled,logTerm,h.deriv_eq,h.eq_of_nhds]
    unfold X ψ
    rw [log_derivative_automorphism hu hb (hz i)]
    ring
  · have h := congrArg (fun μ : Measure (ι → ℝ) => μ.prod (constantMeasure q)) hXZ
    dsimp only at h
    rw [← Measure.map_id (μ := constantMeasure q),Measure.map_prod_map _ _ hx measurable_id,
      Measure.map_prod_map _ _ hz' measurable_id] at h
    let F := fun p : (ι → ℝ) × ℝ => fun i => p.1 i + p.2
    have hf : Measurable F := by unfold F; fun_prop
    have h' := congrArg (Measure.map F) h
    rw [Measure.map_map hf (hx.prodMap measurable_id),Measure.map_map hf (hz'.prodMap measurable_id)] at h'
    exact h'

theorem countable_cov (t g : Triple) (q : ℝ) (z : ℕ → ℂ)
    (hz : ∀ i, ‖z i‖ < 1) (h0 : z 0 = 0) :
    (source q).map (pulled t g q z) = (source q).map (plain z) := by
  symm
  apply sequence_ext
  · intro I
    have hm : Measurable (I.restrict (π := fun _ => ℝ)) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply _
    rw [Measure.map_map hm (plain_measurable z),Measure.map_map hm (pulled_measurable t g q z)]
    exact (finite_cov t g q (fun i : I => z i) (fun i => hz i)).symm
  intro n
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
  exact ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ =>
    (Real.exp_pos _).le)).mp hi.hasFiniteIntegral).ne

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmInteractions -/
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
local instance bCountPalmCovariance : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology


open MobiusChart ModeChange CriticalLocalization
/-! The insertion at each mark gains half of each endpoint log derivative.
The pair density and translated zero mode jointly cancel the three Jacobians. -/

def markSum (t g : Triple) :=
  logTerm t g (pole t) + logTerm t g (MobiusChart.second t) + logTerm t g (MobiusChart.third t)

def pot (a : ℝ) (t : Triple) (v : ℂ) :=
  -a * (Real.log ‖v - pole t‖ + Real.log ‖v - MobiusChart.second t‖ +
    Real.log ‖v - MobiusChart.third t‖)

def charge (a : ℝ) := boundaryCharge a - 3*a/2
def offset (a : ℝ) (t g : Triple) := -(a/2) * markSum t g

theorem potential_move (a : ℝ) (t g : Triple) {v : ℂ} (hv : ‖v‖ < 1) :
    pot a g (MobiusChart.normalize t g v) + boundaryCharge a * logTerm t g v =
    pot a t v + charge a * logTerm t g v + offset a t g := by
  have hn {w : ℂ} (h : ‖w‖ = 1) : v ≠ w := fun e => hv.ne ((congrArg norm e).trans h)
  have h₁ : ‖pole t‖ = 1 := t.property.1
  have h₂ : ‖MobiusChart.second t‖ = 1 := t.property.2.1
  have h₃ : ‖MobiusChart.third t‖ = 1 := t.property.2.2.1
  obtain ⟨hp,hs,ht⟩ := normalize_marks t g
  unfold pot
  rw [← hp,← hs,← ht,log_chord t g hv.le h₁.le (hn h₁),log_chord t g hv.le h₂.le (hn h₂),
    log_chord t g hv.le h₃.le (hn h₃)]
  unfold charge offset markSum
  ring

def exponent (a : ℝ) (t : Triple) :=
  -(a^2/2) * (Real.log ‖MobiusChart.second t - pole t‖ +
    Real.log ‖MobiusChart.third t - pole t‖ +
    Real.log ‖MobiusChart.third t - MobiusChart.second t‖)

def density (a : ℝ) (t : Triple) := interaction a (marks t).1 (marks t).2.1 (marks t).2.2

theorem density_exp (a : ℝ) (t : Triple) : density a t = ENNReal.ofReal (Real.exp (exponent a t)) := by
  simp only [density,interaction,factor,kernel,Complex.ofReal_one,one_mul,exponent,
    mul_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_mul (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le]
  rfl

theorem exponent_move (a : ℝ) (t g : Triple) :
    exponent a g = exponent a t - a^2/2 * markSum t g := by
  have h₁ : ‖pole t‖ = 1 := t.property.1
  have h₂ : ‖MobiusChart.second t‖ = 1 := t.property.2.1
  have h₃ : ‖MobiusChart.third t‖ = 1 := t.property.2.2.1
  obtain ⟨h,h',h''⟩ := marks_distinct t
  have h₄ : MobiusChart.second t ≠ pole t := fun e => h.symm (Subtype.ext e)
  have h₅ : MobiusChart.third t ≠ pole t := fun e => h'.symm (Subtype.ext e)
  have h₆ : MobiusChart.third t ≠ MobiusChart.second t := fun e => h''.symm (Subtype.ext e)
  obtain ⟨hp,hs,ht⟩ := normalize_marks t g
  unfold exponent
  rw [← hp,← hs,← ht,log_chord t g h₂.le h₁.le h₄,log_chord t g h₃.le h₁.le h₅,
    log_chord t g h₃.le h₂.le h₆]
  unfold markSum
  ring

def jacobian (t g : Triple) := ENNReal.ofReal (Real.exp (markSum t g))

theorem jacobian_eq (t g : Triple) : jacobian t g = ENNReal.ofReal
    (‖deriv (MobiusChart.normalize t g) (pole t)‖ *
      ‖deriv (MobiusChart.normalize t g) (MobiusChart.second t)‖ *
      ‖deriv (MobiusChart.normalize t g) (MobiusChart.third t)‖) := by
  have h {w : ℂ} (hw : ‖w‖ = 1) : Real.exp (logTerm t g w) =
      ‖deriv (MobiusChart.normalize t g) w‖ :=
    Real.exp_log (norm_pos_iff.mpr (deriv_closed_ne_zero t g (mem_closedBall_zero_iff.mpr hw.le)))
  rw [jacobian,markSum,Real.exp_add,Real.exp_add,h (show ‖pole t‖ = 1 from t.property.1),
    h (show ‖MobiusChart.second t‖ = 1 from t.property.2.1),
    h (show ‖MobiusChart.third t‖ = 1 from t.property.2.2.1)]

theorem cancellation {a : ℝ} (ha : 0 < a) (t g : Triple) :
    jacobian t g * density a g * ENNReal.ofReal (Real.exp (charge a * offset a t g)) =
    density a t := by
  rw [jacobian,density_exp,density_exp,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,exponent_move a t g]
  congr 2
  unfold charge offset boundaryCharge
  field_simp
  ring

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmEquivariance -/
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
local instance bCountPalmInteractions : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology


open MobiusChart ModeChange CriticalLocalization
/-! The three-insertion infinite measure on harmonic readings, in chart coordinates. -/

def insertSeq (a : ℝ) (t : Triple) (z : ℕ → ℂ) (v : Ω) (i : ℕ) := v i + pot a t (z i)

def readings (a : ℝ) (t : Triple) (z : ℕ → ℂ) := insertSeq a t z ∘ plain z

def carried (a : ℝ) (t g : Triple) (z : ℕ → ℂ) (p : Ω × ℝ) (i : ℕ) :=
  readings a g (MobiusChart.normalize t g ∘ z) p i + boundaryCharge a * logTerm t g (z i)

theorem insertSeq_meas (a : ℝ) (t : Triple) (z : ℕ → ℂ) : Measurable (insertSeq a t z) :=
  measurable_pi_lambda _ fun _ => (measurable_pi_apply _).add measurable_const

theorem readings_meas (a : ℝ) (t : Triple) (z : ℕ → ℂ) : Measurable (readings a t z) :=
  (insertSeq_meas a t z).comp (plain_measurable z)

theorem carried_meas (a : ℝ) (t g : Triple) (z : ℕ → ℂ) : Measurable (carried a t g z) :=
  measurable_pi_lambda _ fun i =>
    ((measurable_pi_apply i).comp (readings_meas a g _)).add measurable_const

theorem carried_decomp (a : ℝ) (t g : Triple) {z : ℕ → ℂ} (hz : ∀ i, ‖z i‖ < 1) :
    carried a t g z = (insertSeq a t z ∘ pulled t g (charge a) z) ∘
      (fun p : Ω × ℝ => (p.1,p.2 + offset a t g)) := by
  funext p i
  simp only [carried,readings,insertSeq,Function.comp_apply,plain,pulled]
  linear_combination potential_move a t g (hz i)

theorem carried_law (a : ℝ) (t g : Triple) {z : ℕ → ℂ}
    (hz : ∀ i, ‖z i‖ < 1) (h0 : z 0 = 0) :
    (source (charge a)).map (carried a t g z) =
      ENNReal.ofReal (Real.exp (charge a * offset a t g)) •
      (source (charge a)).map (readings a t z) := by
  have h := pulled_measurable t g (charge a) z
  rw [carried_decomp a t g hz,← Measure.map_map ((insertSeq_meas a t z).comp h) (by fun_prop),
    translated_source,Measure.map_smul,← Measure.map_map (insertSeq_meas a t z) h,
    countable_cov t g _ z hz h0,Measure.map_map (insertSeq_meas a t z) (plain_measurable z)]
  rfl

theorem transport {a : ℝ} (ha : 0 < a) (t g : Triple) {z : ℕ → ℂ}
    (hz : ∀ i, ‖z i‖ < 1) (h0 : z 0 = 0) :
    (jacobian t g * density a g) • (source (charge a)).map (carried a t g z) =
      density a t • (source (charge a)).map (readings a t z) := by
  rw [carried_law a t g hz h0,smul_smul,cancellation ha]

theorem transport_test {a : ℝ} (ha : 0 < a) (t g : Triple) {z : ℕ → ℂ}
    (hz : ∀ i, ‖z i‖ < 1) (h0 : z 0 = 0) {F : Ω → ℝ≥0∞} (hf : Measurable F) :
    (jacobian t g * density a g) *
      (∫⁻ p, F (carried a t g z p) ∂source (charge a)) =
    density a t * (∫⁻ p, F (readings a t z p) ∂source (charge a)) := by
  have h := congrArg (fun μ : Measure Ω => ∫⁻ v, F v ∂μ) (transport ha t g hz h0)
  dsimp only at h
  rw [lintegral_smul_measure,lintegral_smul_measure,lintegral_map hf (carried_meas _ _ _ _),
    lintegral_map hf (readings_meas _ _ _)] at h
  exact h

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmReadings -/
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
local instance bCountPalmEquivariance : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology


open MobiusChart ModeChange CriticalLocalization HarmonicKernel
/-! Identification with the project target and the same probe sequence as
in the joint Palm formula. -/

def rays (i : ℕ) := allRays.z i unitMark
theorem rays_lt (i : ℕ) : ‖rays i‖ < 1 := allRays.inside i unitMark
theorem rays_zero : rays 0 = 0 := by
  simp [rays,allRays,pt,show Nat.unpair 0 = (0,0) by decide,radiusAt]

theorem target_primitive : IsPrimitiveRoot (MobiusChart.second target) 3 := by
  have h := Complex.isPrimitiveRoot_exp 3 (by decide)
  convert h using 1
  change Complex.exp (((2*Real.pi/3 : ℝ) : ℂ) * Complex.I) = _
  push_cast
  congr 1
  ring

theorem target_sq : MobiusChart.third target = MobiusChart.second target ^ 2 := by
  change Complex.exp (((4*Real.pi/3 : ℝ) : ℂ) * Complex.I) =
    Complex.exp (((2*Real.pi/3 : ℝ) : ℂ) * Complex.I)^2
  rw [sq,← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem target_pot (a : ℝ) {v : ℂ} (hv : ‖v‖ < 1) :
    pot a target v = -a * Real.log ‖1-v^3‖ := by
  have hn {w : ℂ} (h : ‖w‖ = 1) : v ≠ w := fun e => hv.ne ((congrArg norm e).trans h)
  rw [pot,target_sq,show pole target = 1 from rfl,log_product target_primitive (hn norm_one)
    (hn target.property.2.1) (hn (by rw [← target_sq]; exact target.property.2.2.1))]

theorem readings_target (a : ℝ) (p : Ω × ℝ) (i : ℕ) :
    readings a target rays p i =
      obs (rays i) p.1 - a * Real.log ‖1 - (rays i)^3‖ + p.2 := by
  simp only [readings,Function.comp_apply,insertSeq,plain,target_pot a (rays_lt i)]
  ring

variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

def insertedAt (t : Triple) (x : Ω) :=
  triplePush a (marks t).1 (marks t).2.1 (marks t).2.2 (record ha hb x)

theorem insertedAt_meas (t : Triple) : Measurable (insertedAt ha hb t) :=
  (push_meas _ _).comp ((push_meas _ _).comp ((push_meas _ _).comp (record_meas ha hb)))

theorem insertedAt_target (x : Ω) :
    insertedAt ha hb target x = anchored target_primitive a (record ha hb x) := by
  have h : (marks target).2.2 = third target_primitive := Subtype.ext target_sq
  unfold insertedAt
  rw [h]
  rfl

theorem readings_at (t : Triple) (p : Ω × ℝ) :
    readings a t rays p = (move a p.2 (insertedAt ha hb t p.1)).1 := by
  funext i
  let v := rays i
  change obs v p.1 + p.2 + pot a t v =
    obs v p.1 + a/2 * K v (ray 1 (marks t).2.2) + a/2 * K v (ray 1 (marks t).2.1) +
    a/2 * K v (ray 1 (marks t).1) + p.2
  rw [boundary_K,boundary_K,boundary_K]
  unfold pot pole MobiusChart.second MobiusChart.third CriticalLocalization.marks
  ring

theorem inserted_good (t : Triple) : ∀ᵐ x ∂Pstd,
    0 < (insertedAt ha hb t x).2 univ ∧ (insertedAt ha hb t x).2 univ ≠ ∞ := by
  obtain ⟨h₁,h₂,h₃⟩ := marks_distinct t
  filter_upwards [triple_positive ha hb (marks t).1 (marks t).2.1 (marks t).2.2,
    triple_finite ha hb h₁ h₂ h₃] with x hx hi using ⟨hx,hi.measure_univ_lt_top.ne⟩

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmMarginal -/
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
local instance bCountPalmReadings : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology


open MobiusChart ModeChange FullField
local instance probMarginal : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
/-! Integrate the equilateral slice and transport the resulting infinite
harmonic-field law to every cyclically ordered triple. -/

theorem rebase_joint (a : ℝ) : Measurable (fun p : R × ℝ => rebase a p.2 p.1) := by
  refine (measurable_pi_lambda _ fun i =>
    ((measurable_pi_apply i).comp measurable_fst.fst).add
      (measurable_const.mul (measurable_snd.div (mass_meas.comp measurable_fst)).log)).prodMk ?_
  apply Measure.measurable_of_measurable_coe
  intro s hs
  exact measurable_snd.ennreal_ofReal.mul ((Measure.measurable_coe hs).comp
    (measurable_snd.comp (unitRecord_meas.comp measurable_fst)))

theorem scale_meas (a : ℝ) : Measurable (fun p : R × ℝ => scaleWeight a (mass p.1) p.2) := by
  have := mass_meas
  unfold scaleWeight
  fun_prop

variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

theorem at_length (t : Triple) {F : Ω → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ p, F (readings a t rays p) ∂source (charge a)) =
      ∫⁻ L : ℝ in Ioi 0, ∫⁻ x, scaleWeight a (mass (insertedAt ha hb t x)) L *
        F (rebase a L (insertedAt ha hb t x)).1 ∂Pstd := by
  have hu : Measurable (fun p : Ω × ℝ => (insertedAt ha hb t p.1,p.2)) :=
    ((insertedAt_meas ha hb t).comp measurable_fst).prodMk measurable_snd
  have hm : Measurable (fun p : Ω × ℝ => scaleWeight a (mass (insertedAt ha hb t p.1)) p.2 *
      F (rebase a p.2 (insertedAt ha hb t p.1)).1) :=
    ((scale_meas a).comp hu).mul (hf.comp (measurable_fst.comp ((rebase_joint a).comp hu)))
  refine Eq.trans ?_ (lintegral_lintegral_swap hm.aemeasurable)
  rw [source,lintegral_prod _ (show Measurable (fun p => F (readings a t rays p)) from hf.comp (readings_meas a t rays)).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [inserted_good ha hb t] with x hx
  have hc : Measurable (fun c => F (readings a t rays (x,c))) :=
    hf.comp ((readings_meas a t rays).comp measurable_prodMk_left)
  have hℓ : 0 < mass (insertedAt ha hb t x) := ENNReal.toReal_pos hx.1.ne' hx.2
  have hd : Measurable (fun c : ℝ => ENNReal.ofReal (Real.exp (-charge a * c))) := by fun_prop
  rw [constantMeasure,lintegral_withDensity_eq_lintegral_mul _ hd hc]
  simp only [Pi.mul_apply,show -charge a = 3*a/2-boundaryCharge a by unfold charge; ring]
  refine (three_change ha hℓ (fun c => F (readings a t rays (x,c)))).trans (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
  rw [readings_at ha hb,move_eq ha hx.1 hx.2 (mem_Ioi.mp hL)]

def targetIntegral (F : Ω → ℝ≥0∞) := ∫⁻ L : ℝ in Ioi 0, marginal ha hb L *
  (∫⁻ x, F (rebase a L (markedRecord ha hb x)).1 ∂sub_tilt ha hb)

theorem at_target {F : Ω → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ p, F (readings a target rays p) ∂source (charge a)) = targetIntegral ha hb F := by
  refine (at_length ha hb target hf).trans (lintegral_congr fun L => ?_)
  simp only [insertedAt_target]
  exact anchor_slice ha hb target_primitive L (hf.comp measurable_fst)

theorem chart_integral (g : Triple) {F : Ω → ℝ≥0∞} (hf : Measurable F) :
    jacobian target g * density a g *
      (∫⁻ p, F (carried a target g rays p) ∂source (charge a)) =
      density a target * targetIntegral ha hb F := by
  rw [transport_test ha target g rays_lt rays_zero hf,at_target ha hb hf]

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmArc -/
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
local instance bCountPalmMarginal : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology


open MobiusChart Real
/-! Arc length change of variables on the closed unit circle. -/
def angle (v : B) := Complex.arg v.val

theorem angle_mem (v : B) : angle v ∈ Ioc (-π) π :=
  ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩

theorem point_angle (v : B) : point (angle v) = v := by
  apply Subtype.ext
  have h := Complex.norm_mul_exp_arg_mul_I v.val
  rw [v.property,Complex.ofReal_one,one_mul] at h
  exact h

theorem angle_point {x : ℝ} (hx : x ∈ Ioc (-π) π) : angle (point x) = x := by
  change Complex.arg (Complex.exp ((x:ℂ) * Complex.I)) = _
  rw [Complex.exp_mul_I,Complex.arg_cos_add_sin_mul_I hx]

theorem undo (t g : Triple) (v : B) : edge g t (edge t g v) = v :=
  Subtype.ext (normalize_inverse t g v.property.le)

def argMap (t g : Triple) (x : ℝ) := angle (edge t g (point x))

theorem project_arg (t g : Triple) (x : ℝ) :
    point (argMap t g x) = edge t g (point x) := point_angle _

theorem arg_inv (t g : Triple) {x : ℝ} (hx : x ∈ Ioc (-π) π) :
    argMap g t (argMap t g x) = x := by
  rw [argMap,project_arg,undo,angle_point hx]

theorem arg_image (t g : Triple) :
    argMap t g '' Ioc (-π) π = Ioc (-π) π := by
  refine Subset.antisymm (image_subset_iff.mpr fun _ _ => angle_mem _) ?_
  exact fun x h => ⟨argMap g t x,angle_mem _,arg_inv g t h⟩

theorem arg_inj (t g : Triple) : InjOn (argMap t g) (Ioc (-π) π) :=
  fun _ hx _ hy he => (arg_inv t g hx).symm.trans
    ((congrArg (argMap g t) he).trans (arg_inv t g hy))

def velocity (x : ℝ) := (point x).val * Complex.I
theorem tangent (x : ℝ) : HasDerivAt (fun y => (point y).val) (velocity x) x := by
  have h := (((hasDerivAt_id' (x:ℂ)).mul_const Complex.I).cexp).comp_ofReal
  simpa only [one_mul] using h

theorem tangent_norm (x : ℝ) : ‖velocity x‖ = 1 := by
  rw [velocity,norm_mul,(point x).property,Complex.norm_I,one_mul]

theorem edge_tangent (t g : Triple) (x : ℝ) :
    HasDerivAt (fun y => (edge t g (point y)).val)
      (velocity x • deriv (MobiusChart.normalize t g) (point x).val) x := by
  have h := (analytic_closed t g (mem_closedBall_zero_iff.mpr (point x).property.le)).differentiableAt
  exact h.hasDerivAt.scomp x (tangent x)

theorem arg_diff (t g : Triple) {x : ℝ} (hx : argMap t g x ≠ π) :
    DifferentiableAt ℝ (argMap t g) x := by
  have hz : (edge t g (point x)).val ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff_arg.mpr ⟨hx,norm_ne_zero_iff.mp (by rw [(edge t g (point x)).property]; simp)⟩
  have h := (Complex.differentiableAt_log hz).restrictScalars ℝ
  have he : argMap t g = Complex.imCLM ∘ (Complex.log ∘ fun y => (edge t g (point y)).val) := by
    funext y
    exact (Complex.log_im _).symm
  rw [he]
  exact Complex.imCLM.differentiableAt.comp x (h.comp x (edge_tangent t g x).differentiableAt)

theorem arg_speed (t g : Triple) {x : ℝ} (hx : argMap t g x ≠ π) :
    |deriv (argMap t g) x| = ‖deriv (MobiusChart.normalize t g) (point x).val‖ := by
  have h := (tangent (argMap t g x)).scomp x (arg_diff t g hx).hasDerivAt
  have he : (fun y => (point y).val) ∘ argMap t g =
      (fun y => (edge t g (point y)).val) := by
    funext y
    exact congrArg Subtype.val (project_arg t g y)
  rw [he] at h
  have hd := congrArg norm (h.unique (edge_tangent t g x))
  simpa only [norm_smul,tangent_norm,mul_one,one_mul,Real.norm_eq_abs] using hd

def angularDomain (t g : Triple) := Ioc (-π) π \ {argMap g t π}

theorem away_cut (t g : Triple) {x : ℝ} (hx : x ∈ angularDomain t g) : argMap t g x ≠ π :=
  fun h => hx.2 ((arg_inv t g hx.1).symm.trans (congrArg (argMap g t) h))

theorem open_image (t g : Triple) : argMap t g '' angularDomain t g = Ioo (-π) π := by
  refine Subset.antisymm (image_subset_iff.mpr fun x hx => ?_) ?_
  · have h : argMap t g x ∈ Ioc (-π) π := angle_mem _
    exact ⟨h.1,lt_of_le_of_ne h.2 (away_cut t g hx)⟩
  intro y hy
  have h : y ∈ Ioc (-π) π := ⟨hy.1,hy.2.le⟩
  refine ⟨argMap g t y,⟨angle_mem _,?_⟩,arg_inv g t h⟩
  intro h'
  exact hy.2.ne (arg_inj g t h ⟨by linarith [Real.pi_pos],le_rfl⟩ h')

def jac (t g : Triple) (v : B) := ENNReal.ofReal ‖deriv (MobiusChart.normalize t g) v.val‖

theorem jac_meas (t g : Triple) : Measurable (jac t g) := by
  have h : Continuous (fun v : B => deriv (MobiusChart.normalize t g) v.val) :=
    continuous_iff_continuousAt.mpr fun v =>
      (analytic_closed t g (mem_closedBall_zero_iff.mpr v.property.le)).deriv.continuousAt.comp
        continuous_subtype_val.continuousAt
  exact h.norm.measurable.ennreal_ofReal

theorem angular_change (t g : Triple) (F : B → ℝ≥0∞) :
    (∫⁻ x in Ioc (-π) π, F (point x)) =
      ∫⁻ x in Ioc (-π) π, jac t g (point x) * F (edge t g (point x)) := by
  have hm : MeasurableSet (angularDomain t g) :=
    measurableSet_Ioc.diff (measurableSet_singleton _)
  have hd (x : ℝ) (hx : x ∈ angularDomain t g) : HasDerivWithinAt (argMap t g)
      (deriv (argMap t g) x) (angularDomain t g) x :=
    (arg_diff t g (away_cut t g hx)).hasDerivAt.hasDerivWithinAt
  have he : angularDomain t g =ᵐ[volume] Ioc (-π) π := by
    have hn : ∀ᵐ x : ℝ ∂volume, x ≠ argMap g t π := by simp [ae_iff]
    filter_upwards [hn] with x hx
    exact propext ⟨fun h => h.1,fun h => ⟨h,hx⟩⟩
  have h := lintegral_image_eq_lintegral_abs_deriv_mul hm hd
    ((arg_inj t g).mono (show angularDomain t g ⊆ Ioc (-π) π from diff_subset)) (fun x => F (point x))
  rw [open_image,restrict_Ioo_eq_restrict_Ioc] at h
  refine h.trans ?_
  rw [← Measure.restrict_congr_set he]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hm] with x hx
  rw [arg_speed t g (away_cut t g hx),project_arg]
  rfl

theorem circle_change (t g : Triple) {F : B → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ v, F v ∂mCircle) = ∫⁻ v, jac t g v * F (edge t g v) ∂mCircle := by
  have hm : Measurable (fun v => jac t g v * F (edge t g v)) :=
    (jac_meas t g).mul (hf.comp (edge_meas t g))
  rw [mCircle,arc,lintegral_smul_measure,lintegral_smul_measure,
    lintegral_map hf measurable_point,lintegral_map hm measurable_point,angular_change t g F]

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmGeometry -/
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
local instance bCountPalmArc : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology


open MobiusChart CriticalLocalization PerimeterDraw
/-! Three independent uniform positions, then cyclic sorting. -/
def positions := mCircle.prod (mCircle.prod mCircle)
instance positions_prob : IsProbabilityMeasure positions := by unfold positions; infer_instance

theorem positions_good : ∀ᵐ w ∂positions, distinct w :=
  ChartLimit.three_marks_distinct mCircle

def jacThree (t g : Triple) (w : Points) :=
  jac t g w.1 * (jac t g w.2.1 * jac t g w.2.2)

theorem jacThree_meas (t g : Triple) : Measurable (jacThree t g) :=
  ((jac_meas t g).comp measurable_fst).mul (((jac_meas t g).comp measurable_snd.fst).mul
    ((jac_meas t g).comp measurable_snd.snd))

theorem edge_map (t g : Triple) : (mCircle.withDensity (jac t g)).map (edge t g) = mCircle := by
  ext s hs
  let f := s.indicator (1 : B → ℝ≥0∞)
  have hf : Measurable f := (show Measurable (1 : B → ℝ≥0∞) from measurable_const).indicator hs
  have h := circle_change t g hf
  rw [← lintegral_indicator_one hs,lintegral_map hf (edge_meas t g),
    lintegral_withDensity_eq_lintegral_mul _ (jac_meas t g) (show Measurable (fun v => f (edge t g v)) from hf.comp (edge_meas t g))]
  simpa only [Pi.mul_apply,Function.comp_apply,f,lintegral_indicator_one hs] using h.symm

theorem positions_map (t g : Triple) :
    (positions.withDensity (jacThree t g)).map (TripleAction.move t g) = positions := by
  have hj := jac_meas t g
  let μ := mCircle.withDensity (jac t g)
  have h : μ.map (edge t g) = mCircle := edge_map t g
  haveI : IsFiniteMeasure μ := by
    constructor
    have he := congrArg (fun ν : Measure B => ν univ) h
    simp only [Measure.map_apply (edge_meas t g) MeasurableSet.univ,preimage_univ] at he
    rw [he]
    exact measure_lt_top _ _
  have h₂ := Measure.map_prod_map μ μ (edge_meas t g) (edge_meas t g)
  rw [h] at h₂
  have h₃ := Measure.map_prod_map μ (μ.prod μ) (edge_meas t g)
    ((edge_meas t g).prodMap (edge_meas t g))
  rw [h,← h₂] at h₃
  unfold μ at h₃
  rw [prod_withDensity hj hj,prod_withDensity hj
    (show Measurable (fun w : B × B => jac t g w.1 * jac t g w.2) from (hj.comp measurable_fst).mul (hj.comp measurable_snd))] at h₃
  exact h₃.symm

theorem positions_change (t g : Triple) {F : Points → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ w, F w ∂positions) = ∫⁻ w, jacThree t g w * F (TripleAction.move t g w) ∂positions := by
  have h := congrArg (fun μ => ∫⁻ w, F w ∂μ) (positions_map t g)
  dsimp only at h
  rw [lintegral_map hf (TripleAction.move_meas t g),lintegral_withDensity_eq_lintegral_mul _
    (jacThree_meas t g) (show Measurable (fun w => F (TripleAction.move t g w)) from hf.comp (TripleAction.move_meas t g))] at h
  exact h.symm

def logVolume (r : Triple) := 2 * exponent 1 r
def volumeFactor (r : Triple) := ENNReal.ofReal (Real.exp (logVolume r))

theorem volume_cont : Continuous logVolume := by
  have hd (r : Triple) : MobiusChart.third r ≠ MobiusChart.second r := by
    intro he
    exact (marks_distinct r).2.2 (Subtype.ext he.symm)
  have h₁ (r : Triple) : ‖MobiusChart.second r - pole r‖ ≠ 0 :=
    (norm_sub_pos_iff.mpr r.property.2.2.2.1.symm).ne'
  have h₂ (r : Triple) : ‖MobiusChart.third r - pole r‖ ≠ 0 :=
    (norm_sub_pos_iff.mpr r.property.2.2.2.2.1.symm).ne'
  have h₃ (r : Triple) : ‖MobiusChart.third r - MobiusChart.second r‖ ≠ 0 :=
    (norm_sub_pos_iff.mpr (hd r)).ne'
  have hp : Continuous pole := continuous_subtype_val.fst
  have hs : Continuous MobiusChart.second := continuous_subtype_val.snd.fst
  have ht : Continuous MobiusChart.third := continuous_subtype_val.snd.snd
  exact continuous_const.mul (continuous_const.mul
    ((((hs.sub hp).norm.log h₁).add ((ht.sub hp).norm.log h₂)).add ((ht.sub hs).norm.log h₃)))

theorem volume_meas : Measurable volumeFactor := volume_cont.measurable.exp.ennreal_ofReal

end DiskDet.TripleAction.Palm

end
end
