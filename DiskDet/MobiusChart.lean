import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Tactic

/-! Three boundary marks determine an affine change of real coordinate after
sending the first mark to infinity by a Cayley transform. Clearing the Cayley
denominator gives a single formula even at the first mark. -/

open Complex Set Filter Topology

namespace DiskDet.MobiusChart
noncomputable section

def cayley (a z : ℂ) := I * ((a + z) / (a - z))

theorem cayley_im (a z : ℂ) :
    (cayley a z).im = (normSq a - normSq z) / normSq (a - z) := by
  simp only [cayley, I_mul_im, div_re, add_re, add_im, sub_re, sub_im, normSq_apply]
  ring

private theorem cayley_real {a z : ℂ} (ha : ‖a‖ = 1) (hz : ‖z‖ = 1) :
    ((cayley a z).re : ℂ) = cayley a z := by
  apply Complex.ext
  · simp
  · simp [cayley_im, normSq_eq_norm_sq, ha, hz]

def mid (a : ℂ) (k t : ℝ) (z : ℂ) := (k : ℂ) * I * (a + z) + (t : ℂ) * (a - z)
def den (a : ℂ) (k t : ℝ) (z : ℂ) := mid a k t z + I * (a - z)
def num (a : ℂ) (k t : ℝ) (z : ℂ) := mid a k t z - I * (a - z)
def diskMap (a b : ℂ) (k t : ℝ) (z : ℂ) := b * num a k t z / den a k t z

private theorem norm_identity (a z : ℂ) (k t : ℝ) :
    normSq (den a k t z) - normSq (num a k t z) = 4 * k * (normSq a - normSq z) := by
  simp [den, num, mid, normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im]
  ring

theorem den_ne_on_closed_disk {a z : ℂ} {k t : ℝ} (ha : ‖a‖ = 1) (hk : 0 < k)
    (hz : ‖z‖ ≤ 1) : den a k t z ≠ 0 := by
  intro hd
  have hn := norm_identity a z k t
  rw [hd, map_zero, normSq_eq_norm_sq a, normSq_eq_norm_sq z, ha] at hn
  have hdelta : 0 ≤ 4 * k * (1 ^ 2 - ‖z‖ ^ 2) := by
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hz 2))
  have hn0 : normSq (num a k t z) = 0 := le_antisymm (by linarith) (normSq_nonneg _)
  have hh := normSq_eq_zero.mp hn0
  have hv : I * (a - z) = 0 := by
    unfold num at hh
    unfold den at hd
    linear_combination (hd - hh) / 2
  have haz : a = z := sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left I_ne_zero)
  subst z
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  simp [den, mid, hk0, I_ne_zero, ha0, ← two_mul] at hd

theorem diskMap_norm_lt_one {a b z : ℂ} {k t : ℝ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hk : 0 < k) (hz : ‖z‖ < 1) : ‖diskMap a b k t z‖ < 1 := by
  have hi := norm_identity a z k t
  simp only [normSq_eq_norm_sq, ha, one_pow] at hi
  have delta : 0 < 4 * k * (1 - ‖z‖ ^ 2) := by
    apply mul_pos (by positivity)
    nlinarith [norm_nonneg z]
  have hlt : ‖num a k t z‖ < ‖den a k t z‖ := by
    nlinarith [norm_nonneg (num a k t z), norm_nonneg (den a k t z)]
  simpa [diskMap, norm_div, norm_mul, hb, div_lt_one (lt_of_le_of_lt (norm_nonneg _) hlt)] using hlt

theorem diskMap_norm_eq_one {a b z : ℂ} {k t : ℝ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hk : 0 < k) (hz : ‖z‖ = 1) : ‖diskMap a b k t z‖ = 1 := by
  have hi := norm_identity a z k t
  simp only [normSq_eq_norm_sq, ha, hz, sub_self, mul_zero] at hi
  have he := (sq_eq_sq₀ (norm_nonneg (den a k t z)) (norm_nonneg (num a k t z))).mp
    (sub_eq_zero.mp hi)
  rw [diskMap, norm_div, norm_mul, hb, one_mul, ← he, div_self (norm_ne_zero_iff.mpr
    (den_ne_on_closed_disk ha hk hz.le))]

private theorem cayley_injective {a z w : ℂ} (ha : a ≠ 0) (hz : a ≠ z) (hw : a ≠ w)
    (h : cayley a z = cayley a w) : z = w := by
  have he := mul_left_cancel₀ I_ne_zero h
  have he' := (div_eq_div_iff (sub_ne_zero.mpr hz) (sub_ne_zero.mpr hw)).mp he
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show a * (z - w) = 0 by linear_combination he' / 2)).resolve_left ha

private theorem map_pole {a b : ℂ} {k t : ℝ} (ha : ‖a‖ = 1) (hk : 0 < k) :
    diskMap a b k t a = b := by
  apply (div_eq_iff (den_ne_on_closed_disk ha hk ha.le)).mpr
  simp [den, num]

private theorem map_ne_pole {a b z : ℂ} {k t : ℝ} (hb : b ≠ 0) (haz : a ≠ z)
    (hd : den a k t z ≠ 0) : b ≠ diskMap a b k t z := by
  intro hh
  have h := mul_left_cancel₀ hb ((div_eq_iff hd).mp hh.symm)
  have he : I * (a - z) = 0 := by
    unfold num den at h
    linear_combination -h / 2
  exact haz (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left I_ne_zero))

private theorem map_cayley {a b z : ℂ} {k t : ℝ} (hb : b ≠ 0) (haz : a ≠ z)
    (hd : den a k t z ≠ 0) :
    cayley b (diskMap a b k t z) = (k : ℂ) * cayley a z + t := by
  have hs : b + diskMap a b k t z = b * (2 * mid a k t z) / den a k t z := by
    simp only [diskMap, add_div' _ _ _ hd]
    congr 1
    unfold den num
    ring
  have hm : b - diskMap a b k t z = b * (2 * I * (a - z)) / den a k t z := by
    rw [diskMap, sub_div' hd]
    congr 1
    unfold den num
    ring
  rw [cayley, hs, hm, div_div_div_cancel_right₀ hd, cayley, mid]
  field_simp [hb, I_ne_zero, sub_ne_zero.mpr haz]

/-- Positive order means that the two finite real Cayley coordinates increase
after the first mark has been sent to infinity. -/
abbrev Triple := {p : ℂ × ℂ × ℂ //
  ‖p.1‖ = 1 ∧ ‖p.2.1‖ = 1 ∧ ‖p.2.2‖ = 1 ∧ p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧
  (cayley p.1 p.2.1).re < (cayley p.1 p.2.2).re}

def pole (p : Triple) := p.val.1
def second (p : Triple) := p.val.2.1
def third (p : Triple) := p.val.2.2
def left (p : Triple) := (cayley (pole p) (second p)).re
def gap (p : Triple) := (cayley (pole p) (third p)).re - left p
def scale (p q : Triple) := gap q / gap p
def shift (p q : Triple) := left q - scale p q * left p
def normalize (p q : Triple) := diskMap (pole p) (pole q) (scale p q) (shift p q)

private theorem gap_pos (p : Triple) : 0 < gap p := sub_pos.mpr p.property.2.2.2.2.2
private theorem scale_pos (p q : Triple) : 0 < scale p q := div_pos (gap_pos q) (gap_pos p)
private theorem pole_ne_zero (p : Triple) : pole p ≠ 0 := by
  have hp : ‖pole p‖ = 1 := p.property.1
  intro h; simp [h] at hp
private theorem den_ne (p q : Triple) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    den (pole p) (scale p q) (shift p q) z ≠ 0 :=
  den_ne_on_closed_disk p.property.1 (scale_pos p q) hz

/-- The rational map sends the three source marks to their prescribed images. -/
theorem normalize_marks (p q : Triple) :
    normalize p q (pole p) = pole q ∧ normalize p q (second p) = second q ∧
    normalize p q (third p) = third q := by
  refine ⟨map_pole p.property.1 (scale_pos p q), ?_, ?_⟩
  · apply cayley_injective (pole_ne_zero q)
      (map_ne_pole (pole_ne_zero q) p.property.2.2.2.1 (den_ne p q p.property.2.1.le))
      q.property.2.2.2.1
    rw [map_cayley (pole_ne_zero q) p.property.2.2.2.1 (den_ne p q p.property.2.1.le),
      ← cayley_real p.property.1 p.property.2.1]
    change _ = cayley q.val.1 q.val.2.1
    rw [← cayley_real q.property.1 q.property.2.1]
    change (scale p q : ℂ) * (left p : ℂ) + (shift p q : ℂ) = (left q : ℂ)
    simp [shift]
  · apply cayley_injective (pole_ne_zero q)
      (map_ne_pole (pole_ne_zero q) p.property.2.2.2.2.1 (den_ne p q p.property.2.2.1.le))
      q.property.2.2.2.2.1
    rw [map_cayley (pole_ne_zero q) p.property.2.2.2.2.1 (den_ne p q p.property.2.2.1.le),
      ← cayley_real p.property.1 p.property.2.2.1]
    change _ = cayley q.val.1 q.val.2.2
    rw [← cayley_real q.property.1 q.property.2.2.1]
    exact_mod_cast (show scale p q * (cayley (pole p) (third p)).re + shift p q =
      (cayley (pole q) (third q)).re by
        have h := div_mul_cancel₀ (gap q) (gap_pos p).ne'
        change scale p q * gap p = gap q at h
        unfold gap at h
        unfold shift
        linarith)

theorem normalize_interior (p q : Triple) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖normalize p q z‖ < 1 :=
  diskMap_norm_lt_one p.property.1 q.property.1 (scale_pos p q) hz

theorem normalize_boundary (p q : Triple) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖normalize p q z‖ = 1 :=
  diskMap_norm_eq_one p.property.1 q.property.1 (scale_pos p q) hz

private theorem normalize_closed (p q : Triple) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖normalize p q z‖ ≤ 1 :=
  hz.lt_or_eq.elim (fun h => (normalize_interior p q h).le) (fun h => (normalize_boundary p q h).le)

/-- The inverse on the entire closed disk is obtained by exchanging the marks. -/
theorem normalize_inverse (p q : Triple) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    normalize q p (normalize p q z) = z := by
  by_cases h : pole p = z
  · subst z; rw [(normalize_marks p q).1, (normalize_marks q p).1]
  have d := den_ne p q hz
  have ne := map_ne_pole (pole_ne_zero q) h d
  have d' := den_ne q p (normalize_closed p q hz)
  apply cayley_injective (pole_ne_zero p) (map_ne_pole (pole_ne_zero p) ne d') h
  rw [map_cayley (pole_ne_zero p) ne d', map_cayley (pole_ne_zero q) h d]
  have hk : (scale q p : ℂ) * (scale p q : ℂ) = 1 := by
    exact_mod_cast (show scale q p * scale p q = 1 by
      unfold scale; field_simp [(gap_pos p).ne', (gap_pos q).ne'])
  simp only [shift, Complex.ofReal_sub, Complex.ofReal_mul]
  linear_combination (cayley (pole p) z - left p) * hk

private theorem continuous_val : Continuous (fun p : Triple => p.val) := continuous_subtype_val
@[fun_prop] private theorem continuous_pole : Continuous pole := continuous_fst.comp continuous_val
@[fun_prop] private theorem continuous_second : Continuous second :=
  continuous_fst.comp (continuous_snd.comp continuous_val)
@[fun_prop] private theorem continuous_third : Continuous third :=
  continuous_snd.comp (continuous_snd.comp continuous_val)

private theorem continuous_cayley_mark (f : Triple → ℂ) (hf : Continuous f)
    (h : ∀ p, pole p ≠ f p) : Continuous fun p => cayley (pole p) (f p) :=
  continuous_const.mul ((continuous_pole.add hf).div (continuous_pole.sub hf)
    (fun p => sub_ne_zero.mpr (h p)))

@[fun_prop] private theorem continuous_left : Continuous left :=
  Complex.continuous_re.comp (continuous_cayley_mark second continuous_second
    fun p => p.property.2.2.2.1)

@[fun_prop] private theorem continuous_gap : Continuous gap :=
  (Complex.continuous_re.comp (continuous_cayley_mark third continuous_third
    fun p => p.property.2.2.2.2.1)).sub continuous_left

abbrev ClosedDisk := Metric.closedBall (0 : ℂ) 1

/-- Simultaneous continuity in both triples and in the evaluation point, even on the circle. -/
theorem continuous_normalize : Continuous (fun x : (Triple × Triple) × ClosedDisk =>
    normalize x.1.1 x.1.2 x.2) := by
  unfold normalize diskMap
  apply Continuous.div ?_ ?_ (fun x => den_ne _ _ (by
    simpa only [dist_zero_right] using (show dist (x.2 : ℂ) 0 ≤ 1 from x.2.property)))
  · unfold num mid shift scale
    fun_prop (disch := intro x; exact (gap_pos _).ne')
  · unfold den mid shift scale
    fun_prop (disch := intro x; exact (gap_pos _).ne')

private def closedMap (r : Triple × Triple) : C(ClosedDisk, ℂ) :=
  ⟨fun z => normalize r.1 r.2 z, continuous_normalize.comp (continuous_const.prodMk continuous_id)⟩

/-- Converging marked triples give uniform convergence on the whole closed disk. -/
theorem normalize_uniform {ι : Type*} {l : Filter ι} {p q : ι → Triple} {P Q : Triple}
    (hp : Tendsto p l (𝓝 P)) (hq : Tendsto q l (𝓝 Q)) :
    TendstoUniformlyOn (fun n => normalize (p n) (q n)) (normalize P Q) l ClosedDisk := by
  letI : CompactSpace ClosedDisk := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  have hc : Continuous closedMap :=
    ContinuousMap.continuous_of_continuous_uncurry _ continuous_normalize
  exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
    (ContinuousMap.tendsto_iff_tendstoUniformly.mp (hc.continuousAt.tendsto.comp (hp.prodMk_nhds hq)))

theorem differentiableOn_normalize (p q : Triple) :
    DifferentiableOn ℂ (normalize p q) (Metric.ball 0 1) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  unfold normalize diskMap
  have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  apply DifferentiableAt.div ?_ ?_ (den_ne p q hz'.le)
  · unfold num mid
    fun_prop
  · unfold den mid
    fun_prop

/-- The first complex derivatives converge locally uniformly in the open disk. -/
theorem normalize_deriv_locallyUniform {ι : Type*} {l : Filter ι} {p q : ι → Triple}
    {P Q : Triple} (hp : Tendsto p l (𝓝 P)) (hq : Tendsto q l (𝓝 Q)) :
    TendstoLocallyUniformlyOn (fun n => deriv (normalize (p n) (q n)))
      (deriv (normalize P Q)) l (Metric.ball 0 1) :=
  ((normalize_uniform hp hq).mono Metric.ball_subset_closedBall).tendstoLocallyUniformlyOn.deriv
    (Eventually.of_forall fun n => differentiableOn_normalize (p n) (q n)) Metric.isOpen_ball

/-- The same convergence holds for every complex derivative. Exchanging the two
triples in the statement gives all the derivatives of the inverse charts. -/
theorem normalize_iteratedDeriv_locallyUniform {ι : Type*} {l : Filter ι} {p q : ι → Triple}
    {P Q : Triple} (hp : Tendsto p l (𝓝 P)) (hq : Tendsto q l (𝓝 Q)) (j : ℕ) :
    TendstoLocallyUniformlyOn (fun n => iteratedDeriv j (normalize (p n) (q n)))
      (iteratedDeriv j (normalize P Q)) l (Metric.ball 0 1) := by
  have hd (a b : Triple) (m : ℕ) :
      DifferentiableOn ℂ (iteratedDeriv m (normalize a b)) (Metric.ball 0 1) := by
    induction m with
    | zero => simpa only [iteratedDeriv_zero] using differentiableOn_normalize a b
    | succ m ih => simpa only [iteratedDeriv_succ] using ih.deriv Metric.isOpen_ball
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using
      ((normalize_uniform hp hq).mono Metric.ball_subset_closedBall).tendstoLocallyUniformlyOn
  | succ j ih =>
    simpa only [iteratedDeriv_succ] using
      (ih.deriv (Eventually.of_forall fun n => hd (p n) (q n) j) Metric.isOpen_ball)

open MeasureTheory TopologicalSpace

private instance : BorelSpace Triple := Subtype.borelSpace _
private instance : SecondCountableTopology Triple := Topology.IsEmbedding.subtypeVal.secondCountableTopology
private instance : PseudoMetrizableSpace Triple := Topology.IsInducing.subtypeVal.pseudoMetrizableSpace

/-- Push a probability measure on the closed disk forward by its three-mark
normalization. This also applies to perimeter measures supported on the circle. -/
def chartPushforward (p q : Triple) (μ : ProbabilityMeasure ClosedDisk) : ProbabilityMeasure ℂ :=
  μ.map (closedMap (p, q)).continuous.measurable.aemeasurable

private theorem chartPushforward_eq (r : Triple × Triple) (μ : ProbabilityMeasure ClosedDisk) :
    chartPushforward r.1 r.2 μ =
      ((diracProba r).prod μ).map continuous_normalize.measurable.aemeasurable := by
  apply Subtype.ext
  simp only [chartPushforward, ProbabilityMeasure.val_eq_to_measure, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_prod, diracProba, ProbabilityMeasure.coe_mk, Measure.dirac_prod]
  rw [Measure.map_map continuous_normalize.measurable measurable_prodMk_left]
  rfl

/-- If the length measures converge weakly and both triples converge without
a collision, the length measures pushed into the new charts converge weakly. -/
theorem tendsto_chartPushforward {ι : Type*} {l : Filter ι} {p q : ι → Triple} {P Q : Triple}
    {μ : ι → ProbabilityMeasure ClosedDisk} {ν : ProbabilityMeasure ClosedDisk}
    (hp : Tendsto p l (𝓝 P)) (hq : Tendsto q l (𝓝 Q)) (hμ : Tendsto μ l (𝓝 ν)) :
    Tendsto (fun n => chartPushforward (p n) (q n) (μ n)) l (𝓝 (chartPushforward P Q ν)) := by
  simp_rw [fun a b μ => chartPushforward_eq (a, b) μ]
  apply ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ _ continuous_normalize
  have hd : Tendsto (fun n => diracProba (p n, q n)) l (𝓝 (diracProba (P, Q))) :=
    continuous_diracProba.continuousAt.tendsto.comp (hp.prodMk_nhds hq)
  exact ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hd.prodMk_nhds hμ)

theorem deriv_normalize_ne_zero (p q : Triple) {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    deriv (normalize p q) z ≠ 0 := by
  have hnorm : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  have him : normalize p q z ∈ Metric.ball (0 : ℂ) 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using normalize_interior p q hnorm
  have he : (normalize q p ∘ normalize p q) =ᶠ[𝓝 z] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    have h : ‖w‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hw
    exact normalize_inverse p q h.le
  have h := he.deriv_eq
  rw [deriv_comp z ((differentiableOn_normalize q p).differentiableAt (Metric.isOpen_ball.mem_nhds him))
    ((differentiableOn_normalize p q).differentiableAt (Metric.isOpen_ball.mem_nhds hz)), deriv_id] at h
  intro hzero
  simp [hzero] at h

/-- The deterministic logarithmic term in the Liouville coordinate change
converges at every interior evaluation point. -/
theorem tendsto_log_norm_inverse_deriv {ι : Type*} {l : Filter ι} {p q : ι → Triple}
    {P Q : Triple} (hp : Tendsto p l (𝓝 P)) (hq : Tendsto q l (𝓝 Q))
    {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    Tendsto (fun n => Real.log ‖deriv (normalize (q n) (p n)) z‖) l
      (𝓝 (Real.log ‖deriv (normalize Q P) z‖)) :=
  ((normalize_deriv_locallyUniform hq hp).tendsto_at hz).norm.log
    (norm_ne_zero_iff.mpr (deriv_normalize_ne_zero Q P hz))

private theorem quad_zero {A B C x y z : ℂ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : A * x ^ 2 + B * x + C = 0) (hy : A * y ^ 2 + B * y + C = 0)
    (hz : A * z ^ 2 + B * z + C = 0) (w : ℂ) : A * w ^ 2 + B * w + C = 0 := by
  have h₁ : (A * (x + y) + B) * (x - y) = 0 := by linear_combination hx - hy
  have h₂ : (A * (x + z) + B) * (x - z) = 0 := by linear_combination hx - hz
  have e₁ := (mul_eq_zero.mp h₁).resolve_right (sub_ne_zero.mpr hxy)
  have e₂ := (mul_eq_zero.mp h₂).resolve_right (sub_ne_zero.mpr hxz)
  have h₃ : A * (y - z) = 0 := by linear_combination e₁ - e₂
  obtain rfl := (mul_eq_zero.mp h₃).resolve_right (sub_ne_zero.mpr hyz)
  simp_all

/-- Any fractional-linear map with no pole on the closed disk that sends the
same three marks to the prescribed images agrees with the normalization there. -/
theorem normalize_unique (p q : Triple) (A B C D : ℂ)
    (hden : ∀ z : ℂ, ‖z‖ ≤ 1 → C * z + D ≠ 0)
    (h₁ : (A * pole p + B) / (C * pole p + D) = pole q)
    (h₂ : (A * second p + B) / (C * second p + D) = second q)
    (h₃ : (A * third p + B) / (C * third p + D) = third q)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (A * z + B) / (C * z + D) = normalize p q z := by
  let k : ℂ := scale p q
  let t : ℂ := shift p q
  let a := pole p
  let b := pole q
  let N := b * (k * I - t + I)
  let M := b * (k * I + t - I) * a
  let S := k * I - t - I
  let R := (k * I + t + I) * a
  have hd (w : ℂ) : den (pole p) (scale p q) (shift p q) w = S * w + R := by
    dsimp [S, R, k, t, a, den, mid]; ring
  have hn (w : ℂ) : pole q * num (pole p) (scale p q) (shift p q) w = N * w + M := by
    dsimp [N, M, k, t, a, b, num, mid]; ring
  have he (w : ℂ) (hw : ‖w‖ ≤ 1) :
      (A * w + B) / (C * w + D) = normalize p q w ↔
      (A*S-N*C)*w^2 + (A*R+B*S-N*D-M*C)*w + (B*R-M*D) = 0 := by
    have h' : S*w+R ≠ 0 := hd w ▸ den_ne p q hw
    rw [normalize, diskMap, hd, hn, div_eq_div_iff (hden w hw) h']
    constructor <;> intro h <;> linear_combination h
  obtain ⟨e₁, e₂, e₃⟩ := normalize_marks p q
  have h23 : second p ≠ third p := by
    have h : (cayley (pole p) (second p)).re < (cayley (pole p) (third p)).re := p.property.2.2.2.2.2
    intro hh; rw [hh] at h; exact (lt_irrefl _ h)
  exact (he z hz).mpr (quad_zero p.property.2.2.2.1 p.property.2.2.2.2.1 h23
    ((he _ p.property.1.le).mp (h₁.trans e₁.symm))
    ((he _ p.property.2.1.le).mp (h₂.trans e₂.symm))
    ((he _ p.property.2.2.1.le).mp (h₃.trans e₃.symm)) z)

/-- A triple in sampling order. The first point is the pivot, and no two coincide. -/
abbrev LabelledTriple := {p : ℂ × ℂ × ℂ //
  ‖p.1‖ = 1 ∧ ‖p.2.1‖ = 1 ∧ ‖p.2.2‖ = 1 ∧ p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2}

private def coord₂ (p : LabelledTriple) := (cayley p.val.1 p.val.2.1).re
private def coord₃ (p : LabelledTriple) := (cayley p.val.1 p.val.2.2).re

private theorem coords_ne (p : LabelledTriple) : coord₂ p ≠ coord₃ p := by
  intro h
  obtain ⟨ha, hb, hc, hab, hac, hbc⟩ := p.property
  have h₀ : p.val.1 ≠ 0 := by intro eq; simp [eq] at ha
  apply hbc (cayley_injective h₀ hab hac _)
  rw [← cayley_real ha hb, ← cayley_real ha hc]
  exact congrArg Complex.ofReal h

private def swapped (p : LabelledTriple) : ℂ × ℂ × ℂ := (p.val.1, p.val.2.2, p.val.2.1)

/-- Sort the last two sampled marks in increasing real Cayley order from the first. -/
def sortMarks (p : LabelledTriple) : Triple :=
  ⟨if coord₂ p < coord₃ p then p.val else swapped p, by
    obtain ⟨ha, hb, hc, hab, hac, _⟩ := p.property
    split
    · rename_i h; exact ⟨ha, hb, hc, hab, hac, h⟩
    · rename_i h; exact ⟨ha, hc, hb, hac, hab, lt_of_le_of_ne (le_of_not_gt h) (coords_ne p).symm⟩⟩

theorem sortMarks_val (p : LabelledTriple) : (sortMarks p).val =
    if (cayley p.val.1 p.val.2.1).re < (cayley p.val.1 p.val.2.2).re then p.val
    else (p.val.1, p.val.2.2, p.val.2.1) := rfl

private theorem continuous_coord {f : LabelledTriple → ℂ} (hf : Continuous f)
    (h : ∀ p, p.val.1 ≠ f p) : Continuous fun p => (cayley p.val.1 (f p)).re := by
  have hv : Continuous (fun p : LabelledTriple => p.val.1) := continuous_fst.comp continuous_subtype_val
  exact Complex.continuous_re.comp (continuous_const.mul ((hv.add hf).div (hv.sub hf)
    (fun p => sub_ne_zero.mpr (h p))))

/-- Cyclic ordering is locally a fixed permutation at every distinct labelled triple. -/
theorem continuous_sortMarks : Continuous sortMarks := by
  have h₂ : Continuous coord₂ := continuous_coord (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
    (fun p => p.property.2.2.2.1)
  have h₃ : Continuous coord₃ := continuous_coord (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
    (fun p => p.property.2.2.2.2.1)
  have hv : Continuous (fun p : LabelledTriple => p.val) := continuous_subtype_val
  have hs : Continuous swapped :=
    (continuous_fst.comp hv).prodMk ((continuous_snd.comp (continuous_snd.comp hv)).prodMk
      (continuous_fst.comp (continuous_snd.comp hv)))
  apply continuous_induced_rng.mpr
  apply continuous_iff_continuousAt.mpr
  intro p
  rcases (coords_ne p).lt_or_gt with hp | hp
  · apply hv.continuousAt.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt h₂ h₃).mem_nhds hp] with r hr
    exact if_pos hr
  · apply hs.continuousAt.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt h₃ h₂).mem_nhds hp] with r hr
    exact if_neg (not_lt_of_gt hr)

theorem measurable_sortMarks : Measurable sortMarks := continuous_sortMarks.measurable

/-- Labelled samples converging to distinct marks give uniformly converging charts
after sorting, with the same conclusion for inverse charts on exchanging the triples. -/
theorem normalize_sorted_uniform {ι : Type*} {l : Filter ι} {p q : ι → LabelledTriple}
    {P Q : LabelledTriple} (hp : Tendsto p l (𝓝 P)) (hq : Tendsto q l (𝓝 Q)) :
    TendstoUniformlyOn (fun n => normalize (sortMarks (p n)) (sortMarks (q n)))
      (normalize (sortMarks P) (sortMarks Q)) l ClosedDisk :=
  normalize_uniform (continuous_sortMarks.continuousAt.tendsto.comp hp)
    (continuous_sortMarks.continuousAt.tendsto.comp hq)

end
end DiskDet.MobiusChart
