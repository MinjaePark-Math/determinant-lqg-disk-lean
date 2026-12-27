import DiskDet.CircleProcessLaw
import Mathlib.MeasureTheory.Integral.Indicator

/-! ## DoubleRadialTilt -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdInteriorTiltInDoubleRadialTilt : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountInteriorTiltInDoubleRadialTilt : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

/-! The change of measure for two insertions, applied to the whole
sequence of barrier tests at both ends. -/
def tiltedObs (a : ℝ) (v w : ℂ) (x : Ω) (z : ℂ) :=
  obs z x + a/2 * K z w + a/2 * K z v

theorem double_tilt {ι : Type*} (z : ι → ℂ) (hz : ∀ i, ‖z i‖ < 1)
    {v w : ℂ} (hv : ‖v‖ < 1) (hw : ‖w‖ < 1) (a : ℝ)
    {F : (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, bias a v x * (bias a w x * F (fun i => obs (z i) x)) ∂Pstd) =
      ENNReal.ofReal (Real.exp (a^2/4 * K v w)) *
        ∫⁻ x, F (fun i => tiltedObs a v w x (z i)) ∂Pstd := by
  let Z := Sum.elim z (fun _ : Unit => w)
  have hZ : ∀ i, ‖Z i‖ < 1 := by rintro (i|i); exact hz i; exact hw
  let G := fun y : (ι ⊕ Unit) → ℝ =>
    HalfPlane.tilt (a/2) (K w w) (y (.inr ())) * F (fun i => y (.inl i))
  have hG : Measurable G := by
    unfold G
    exact Measurable.mul (by unfold HalfPlane.tilt; fun_prop)
      (hF.comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _))
  refine (tilt_test Z hZ hv a hG).trans ?_
  let H := fun y : ι → ℝ => F (fun i => y i + a/2 * K (z i) v)
  have hH : Measurable H := hF.comp (measurable_pi_lambda _ fun _ =>
    (measurable_pi_apply _).add measurable_const)
  refine Eq.trans ?_ (congrArg (fun u => ENNReal.ofReal (Real.exp (a^2/4 * K v w)) * u)
    (tilt_test z hz hw a hH))
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  simp only [G,Z,Sum.elim_inr,Sum.elim_inl, H, bias,HalfPlane.tilt,← mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,kernel_symm v w]
  congr 2
  ring

def ray (r : ℝ) (z : B) : ℂ := (r : ℂ) * z.val

theorem ray_lt {r : ℝ} (hr : r ∈ Irad) (z : B) : ‖ray r z‖ < 1 :=
  (radial_norm hr.1 z).trans_lt hr.2

theorem ray_bias {r : ℝ} (hr : r ∈ Irad) (a : ℝ) (z : B) (x : Ω) :
    bias a (ray r z) x = ENNReal.ofReal (approx a r z x) := by
  unfold bias HalfPlane.tilt approx weight obs
  rw [diagonal (ray_lt hr z),show ‖ray r z‖ = r from radial_norm hr.1 z]
  congr 2
  unfold ray
  ring

def below (N : ℕ) (y : ℕ → ℝ) := ∀ j : ℕ, N ≤ j → y j ≤ 2*j
theorem below_meas (N : ℕ) : MeasurableSet {y | below N y} := by
  simp only [below,setOf_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_pi_apply _) measurable_const

def pathAt (z : B) (x : Ω) := fun j => obs (pt j z) x

open Classical in
def held (N : ℕ) (a r : ℝ) (z : B) (x : Ω) : ℝ :=
  if below N (pathAt z x) then approx a r z x else 0

theorem held_meas (N : ℕ) (a r : ℝ) : Measurable (fun p : B × Ω => held N a r p.1 p.2) := by
  have h : Measurable (fun p : B × Ω => pathAt p.1 p.2) := by
    apply measurable_pi_lambda
    intro n
    unfold pathAt obs pt
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.limUnder
    intro k
    apply Continuous.stronglyMeasurable
    apply continuous_finset_sum
    intro j _
    exact (continuous_apply j |>.comp continuous_snd).smul
      ((continuous_mode j).comp (by fun_prop :
        Continuous (fun p : B × Ω => (radiusAt n : ℂ) * p.1.val)))
  exact Measurable.ite (h (below_meas N)) (measurable_approx _ _) measurable_const

theorem held_nonneg (N : ℕ) (a r : ℝ) (z : B) (x : Ω) : 0 ≤ held N a r z x := by
  unfold held
  split
  · exact (Real.exp_pos _).le
  · exact le_rfl

theorem held_le (N : ℕ) (a r : ℝ) (z : B) (x : Ω) : held N a r z x ≤ approx a r z x := by
  unfold held
  split
  · exact le_rfl
  · exact (Real.exp_pos _).le

end DiskDet.TripleAction

end
end

/-! ## BarrierPairLaw -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdDoubleRadialTilt : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountDoubleRadialTilt : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

def holdsAt (N : ℕ) (a : ℝ) (v w : ℂ) (x : Ω) (z : B) :=
  below N (fun j => tiltedObs a v w x (pt j z))

theorem holds_meas (N : ℕ) (a : ℝ) (v w : ℂ) (z : B) :
    MeasurableSet {x | holdsAt N a v w x z} := by
  have h : Measurable (fun x j => tiltedObs a v w x (pt j z)) :=
    measurable_pi_lambda _ fun _ =>
      ((obs_meas _).add measurable_const).add measurable_const
  exact h (below_meas N)

def bothAt (N : ℕ) (a r t : ℝ) (z w : B) :=
  {x | holdsAt N a (ray r z) (ray t w) x z ∧ holdsAt N a (ray r z) (ray t w) x w}

theorem both_meas (N : ℕ) (a r t : ℝ) (z w : B) :
    MeasurableSet (bothAt N a r t z w) :=
  (holds_meas _ _ _ _ _).inter (holds_meas _ _ _ _ _)

def mixedHeld (N : ℕ) (a r t : ℝ) (p : B × B) :=
  ∫ x, held N a r p.1 x * held N a t p.2 x ∂Pstd

theorem held_int (N : ℕ) (a : ℝ) {r t : ℝ} (hr : r ∈ Irad) (ht : t ∈ Irad) (z w : B) :
    Integrable (fun x => held N a r z x * held N a t w x) Pstd := by
  have hm (s : ℝ) (y : B) : Measurable (fun x => held N a s y x) := by
    simpa only [Function.comp_def] using (held_meas N a s).comp (measurable_prodMk_left (x := y))
  have h : Integrable (fun x => density a r z x * density a t w x) Pstd := by
    by_contra hn
    exact (Real.exp_ne_zero _) ((radial_moment hr.1 hr.2 ht.1 ht.2 a z w).symm.trans
      (integral_undef hn))
  apply h.mono' ((hm r z).mul (hm t w)).aestronglyMeasurable
  filter_upwards [approx_eq a r hr.1 hr.2,approx_eq a t ht.1 ht.2] with x hx hy
  rw [← hx,← hy,Real.norm_of_nonneg (mul_nonneg (held_nonneg ..) (held_nonneg ..))]
  exact mul_le_mul (held_le ..) (held_le ..) (held_nonneg ..) (Real.exp_pos _).le

theorem mixed_pos (N : ℕ) (a r t : ℝ) (p : B × B) : 0 ≤ mixedHeld N a r t p :=
  integral_nonneg fun _ => mul_nonneg (held_nonneg ..) (held_nonneg ..)

theorem mixed_held_eq (N : ℕ) (a : ℝ) {r t : ℝ} (hr : r ∈ Irad) (ht : t ∈ Irad)
    (z w : B) : mixedHeld N a r t (z,w) =
      kernel a (r*t) (z,w) * ((Pstd) (bothAt N a r t z w)).toReal := by
  classical
  let Z := Sum.elim (fun j => pt j z) (fun j => pt j w)
  have hZ : ∀ i, ‖Z i‖ < 1 := by rintro (i|i) <;> exact pt_lt _ _
  let A := {y : ℕ ⊕ ℕ → ℝ | below N (fun j => y (.inl j)) ∧ below N (fun j => y (.inr j))}
  have hA : MeasurableSet A := by
    have h (u : ℕ → ℕ ⊕ ℕ) : Measurable (fun y : ℕ ⊕ ℕ → ℝ => fun j => y (u j)) :=
      measurable_pi_lambda _ fun _ => measurable_pi_apply _
    exact (h Sum.inl (below_meas N)).inter (h Sum.inr (below_meas N))
  let F := A.indicator (fun _ => (1 : ℝ≥0∞))
  have hF : Measurable F := measurable_const.indicator hA
  have he := double_tilt Z hZ (ray_lt hr z) (ray_lt ht w) a hF
  have e : (fun x => F (fun i => tiltedObs a (ray r z) (ray t w) x (Z i))) =
      (bothAt N a r t z w).indicator (fun _ => (1 : ℝ≥0∞)) := rfl
  have he' : (∫⁻ x, F (fun i => tiltedObs a (ray r z) (ray t w) x (Z i)) ∂Pstd) =
      (Pstd) (bothAt N a r t z w) := by
    rw [e]
    exact lintegral_indicator_one (both_meas ..)
  rw [he'] at he
  have hK : Real.exp (a^2/4 * K (ray r z) (ray t w)) = kernel a (r*t) (z,w) := by
    rw [K,ray,ray,chord,kernel]
    congr 1
    ring
  rw [hK] at he
  have h : ENNReal.ofReal (mixedHeld N a r t (z,w)) =
      ENNReal.ofReal (kernel a (r*t) (z,w)) * (Pstd) (bothAt N a r t z w) := by
    unfold mixedHeld
    rw [ofReal_integral_eq_lintegral_ofReal (held_int N a hr ht z w)
      (ae_of_all _ fun _ => mul_nonneg (held_nonneg ..) (held_nonneg ..))]
    refine Eq.trans ?_ he
    apply lintegral_congr
    intro x
    simp only [F,Set.indicator,A,mem_setOf_eq,Z,Sum.elim_inl,Sum.elim_inr]
    rw [ray_bias hr,ray_bias ht, ENNReal.ofReal_mul (held_nonneg ..)]
    split
    · rename_i h
      have hh : below N (pathAt z x) ∧ below N (pathAt w x) := h
      simp [held,hh.1,hh.2]
    · rename_i h
      have hh : ¬(below N (pathAt z x) ∧ below N (pathAt w x)) := h
      by_cases hz : below N (pathAt z x)
      · simp [held,show ¬below N (pathAt w x) from fun hw => hh ⟨hz,hw⟩]
      · simp [held,hz]
  simpa only [ENNReal.toReal_ofReal (mixed_pos ..),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (show 0 ≤ kernel a (r*t) (z,w) from (Real.exp_pos _).le)]
    using congrArg ENNReal.toReal h

end DiskDet.TripleAction

end
end

/-! ## RadialTruncation -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdDoubleRadialTiltInRadialTruncation : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountDoubleRadialTiltInRadialTruncation : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

/-! Estimates uniform in the radial cutoff, including the cost of
discarding every excursion above a line of slope two after scale N. -/

theorem ray_time {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (j : ℕ) (z w : B) :
    K (pt j z) (ray r w) ≤ 2*j + 4 := by
  have h := norm_sub_norm_le (1 : ℂ) (pt j z * conj (ray r w))
  rw [norm_one,norm_mul,Complex.norm_conj,pt,ray,radial_norm (r_nonneg _),
    radial_norm hr.1] at h
  have h' : Real.exp (-(j:ℝ))/2 ≤ ‖1 - pt j z * conj (ray r w)‖ := by
    rw [← r_time]
    unfold pt ray
    nlinarith [mul_le_of_le_one_right (r_nonneg j) hr.2,sq_nonneg (1-radiusAt j)]
  have ht := Real.log_le_log (half_pos (Real.exp_pos _)) h'
  rw [Real.log_div (Real.exp_pos _).ne' (by norm_num),Real.log_exp] at ht
  rw [K]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem ray_sep {r : ℝ} (hr : 0 ≤ r) (j : ℕ) (z w : B) (h : w ≠ z) :
    K (pt j z) (ray r w) ≤ -2 * Real.log (‖w.val-z.val‖/2) := by
  rw [K,pt,ray,chord]
  exact mul_le_mul_of_nonpos_left
    (Real.log_le_log (half_pos (norm_sub_pos_iff.mpr (mt Subtype.ext h)))
      (chord_bound (mul_nonneg (r_nonneg j) hr) z w)) (by norm_num)

theorem approx_point {r : ℝ} (hr : r ∈ Irad) (a : ℝ) (z : B) {x : Ω} (hx : x ∉ exceptional) :
    approx a r z x = pointWeight a (ray r z) x := by
  change weight a _ (obs (ray r z) x) = _
  rw [obs_eq hx (ray_lt hr z),pointWeight,diagonal (ray_lt hr z),
    show ‖ray r z‖ = r from radial_norm hr.1 z]
  congr 1
  ring

theorem ray_loss {r a : ℝ} (hr : r ∈ Irad) (ha : 0 < a) (hu : a < 2) (N : ℕ) (z : B) :
    (∫⁻ x, ENNReal.ofReal (approx a r z x - held N a r z x) ∂Pstd) ≤ tailLoss a N := by
  let f := fun (j : ℕ) (x : Ω) =>
    if 2*((j+N:ℕ):ℝ) < pathAt z x (j+N) then ENNReal.ofReal (approx a r z x) else 0
  have hf (j) : Measurable (f j) :=
    Measurable.ite (measurableSet_lt measurable_const (obs_meas (pt (j+N) z)))
      ((measurable_approx a r).comp measurable_prodMk_left).ennreal_ofReal measurable_const
  calc
    _ ≤ ∫⁻ x, ∑' j, f j x ∂Pstd := by
      apply lintegral_mono
      intro x
      by_cases h : below N (pathAt z x)
      · simp [held,h]
      simp only [held,if_neg h,sub_zero]
      unfold below at h
      push Not at h
      obtain ⟨j,hj,hh⟩ := h
      refine le_trans ?_ (ENNReal.le_tsum (f := fun i => f i x) (j-N))
      simp only [f,Nat.sub_add_cancel hj,if_pos hh,le_refl]
    _ ≤ _ := by
      rw [lintegral_tsum (fun j => (hf j).aemeasurable)]
      apply ENNReal.tsum_le_tsum
      intro j
      have hK := ray_time (r := r) ⟨hr.1,hr.2.le⟩ (j+N) z z
      rw [kernel_symm (ray r z)] at hK
      refine le_trans ?_ (barrier_loss (ray_lt hr z) (pt_lt (j+N) z) ha hu (pt_diag _ _) hK)
      apply lintegral_mono_ae
      filter_upwards [regular_ae] with x hx
      simp only [f,pathAt,obs_eq hx (pt_lt _ _),approx_point hr a z hx,le_refl]

end DiskDet.TripleAction

end
end

/-! ## RadialPathTail -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdRadialTruncation : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountRadialTruncation : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

theorem path_bound (z : B) (j : ℕ) {c : ℝ} (hc : 0 < c) (C : ℝ) :
    (Pstd) {x | 2*c*j - C < pathAt z x j} ≤
      ENNReal.ofReal (Real.exp (-c^2*j + c*C)) := by
  let A := {x | 2*c*j - C < pathAt z x j}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (obs_meas _)
  have h := exp_three (pt_lt j z) (pt_lt j z) (pt_lt j z) c 0 0 (-c*(2*c*j-C))
  rw [← lintegral_indicator_one hA]
  refine le_trans ?_ (h.le.trans ?_)
  · apply lintegral_mono_ae
    filter_upwards [regular_ae] with x hx
    by_cases hh : x ∈ A
    · rw [indicator_of_mem hh]
      change 2*c*j-C < obs (pt j z) x at hh
      rw [obs_eq hx (pt_lt _ _)] at hh
      simp only [Pi.one_apply,zero_mul,add_zero]
      exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp_iff.mpr
        (by linarith [mul_le_mul_of_nonneg_left hh.le hc.le]))
    · rw [indicator_of_notMem hh]; exact zero_le _
  · rw [pt_diag]
    apply le_of_eq
    congr 2
    ring

theorem path_small (z : B) {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∀ᵐ x ∂Pstd, ∀ᶠ j : ℕ in atTop, pathAt z x j ≤ 2*c*j - C := by
  have hs : Summable (fun j : ℕ => Real.exp (-c^2*j + c*C)) := by
    have h := summable_geometric_of_lt_one (Real.exp_pos (-c^2)).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (sq_pos_of_pos hc)))
    simpa only [Real.exp_add,mul_comm (-c^2),Real.exp_nat_mul] using
      h.mul_right (Real.exp (c*C))
  have h := ae_eventually_notMem (μ := Pstd) (s := fun j : ℕ =>
    {x | 2*c*j - C < pathAt z x j}) (ne_top_of_le_ne_top
      hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun j => path_bound z j hc C))
  simpa only [mem_setOf_eq,not_lt] using h

theorem path_no_equal (z : B) {j : ℕ} (hj : 0 < j) (C : ℝ) :
    ∀ᵐ x ∂Pstd, pathAt z x j ≠ C := by
  have hn : (2*(j:ℝ)).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
  haveI := noAtoms_gaussianReal (μ := 0) hn
  have h : (Pstd).map (fun x => pathAt z x j) = gaussianReal 0 (2*(j:ℝ)).toNNReal := by
    refine (Measure.map_congr ?_).trans (level_law j z)
    filter_upwards [regular_ae] with x hx
    exact (obs_eq hx (pt_lt j z)).trans (level_eq j z hx).symm
  have he : (Pstd).map (fun x => pathAt z x j) {C} = 0 := by rw [h,measure_singleton]
  rw [Measure.map_apply (show Measurable (fun x => pathAt z x j) from obs_meas (pt j z))
    (measurableSet_singleton _)] at he
  simpa only [ae_iff,not_ne_iff] using he

end DiskDet.TripleAction

end
end

/-! ## RadialBarrierLimit -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdBarrierPairLaw : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountBarrierPairLaw : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

theorem ray_cont (z w : B) (j : ℕ) :
    ContinuousAt (fun r => K (pt j z) (ray r w)) 1 := by
  have hn : ‖1 - pt j z * conj (ray 1 w)‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    apply sub_ne_zero.mpr
    intro e
    have h := congrArg norm e
    rw [norm_one,norm_mul,Complex.norm_conj,ray,radial_norm (by norm_num : (0:ℝ) ≤ 1),
      mul_one] at h
    exact (pt_lt j z).ne h.symm
  unfold K
  apply continuousAt_const.mul
  exact (show ContinuousAt (fun r => ‖1 - pt j z * conj (ray r w)‖) 1 by unfold ray; fun_prop).log hn

theorem shift_bound (z w : B) (hne : w ≠ z) (j : ℕ) {r t a : ℝ}
    (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 < a) (x : Ω)
    (hx : pathAt z x j ≤ 2*((2-a)/2)*j -
      (2*a - a * Real.log (‖w.val-z.val‖/2))) :
    tiltedObs a (ray r z) (ray t w) x (pt j z) ≤ 2*j := by
  unfold tiltedObs
  unfold pathAt at hx
  linarith [mul_le_mul_of_nonneg_left (ray_time hr j z z) ha.le,
    mul_le_mul_of_nonneg_left (ray_sep ht.1 j z w hne) ha.le]

theorem holds_stable {N : ℕ} (hN : 0 < N) (z w : B) (hne : w ≠ z)
    {a : ℝ} (ha : 0 < a) (hu : a < 2)
    {u v : ℕ → ℝ} (hr : ∀ n, u n ∈ Irad) (ht : ∀ n, v n ∈ Irad)
    (lu : Tendsto u atTop (𝓝 1)) (lv : Tendsto v atTop (𝓝 1)) :
    ∀ᵐ x ∂Pstd, ∀ᶠ n in atTop,
      holdsAt N a (ray (u n) z) (ray (v n) w) x z ↔ holdsAt N a (ray 1 z) (ray 1 w) x z := by
  let C := fun j : ℕ => 2*(j:ℝ) - a/2*K (pt j z) (ray 1 w) - a/2*K (pt j z) (ray 1 z)
  have he : ∀ᵐ x ∂Pstd, ∀ j : ℕ, N ≤ j → pathAt z x j ≠ C j :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj => path_no_equal z (hN.trans_le hj) _
  filter_upwards [he,path_small z (half_pos (sub_pos.mpr hu))
    (2*a - a * Real.log (‖w.val-z.val‖/2))] with x hx htail
  obtain ⟨k,hk⟩ := eventually_atTop.1 htail
  let Y := fun r t j => tiltedObs a (ray r z) (ray t w) x (pt j z)
  have hf (j : ℕ) : ∀ᶠ n in atTop, N ≤ j →
      (Y (u n) (v n) j ≤ 2*j ↔ Y 1 1 j ≤ 2*j) := by
    by_cases hj : N ≤ j
    · have hlim : Tendsto (fun n => Y (u n) (v n) j) atTop (𝓝 (Y 1 1 j)) :=
        (tendsto_const_nhds.add (((ray_cont z w j).tendsto.comp lv).const_mul _)).add
          (((ray_cont z z j).tendsto.comp lu).const_mul _)
      have hh : Y 1 1 j ≠ 2*j := by
        intro h
        apply hx j hj
        unfold Y tiltedObs at h
        unfold C pathAt
        linarith
      rcases lt_or_gt_of_ne hh with h|h
      · filter_upwards [hlim.eventually (gt_mem_nhds h)] with n hn using
          fun _ => iff_of_true hn.le h.le
      · filter_upwards [hlim.eventually (lt_mem_nhds h)] with n hn using
          fun _ => iff_of_false (not_le.mpr hn) (not_le.mpr h)
    exact Eventually.of_forall fun _ h => (hj h).elim
  filter_upwards [(eventually_all_finset (Finset.range k)).mpr (fun j _ => hf j)] with n hn
  unfold holdsAt below
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  by_cases h : j < k
  · exact hn j (Finset.mem_range.mpr h) hj
  have hs := hk j (le_of_not_gt h)
  have ho : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  exact iff_of_true (shift_bound z w hne j ⟨(hr n).1,(hr n).2.le⟩
    ⟨(ht n).1,(ht n).2.le⟩ ha x hs) (shift_bound z w hne j ho ho ha x hs)

theorem holds_swap (N : ℕ) (a : ℝ) (v w : ℂ) (x : Ω) (z : B) :
    holdsAt N a v w x z ↔ holdsAt N a w v x z := by
  simp only [holdsAt,tiltedObs,add_right_comm (obs _ x) _ (a / 2 * K _ v)]

def heldKernel (N : ℕ) (a : ℝ) (p : B × B) :=
  kernel a 1 p * ((Pstd) (bothAt N a 1 1 p.1 p.2)).toReal

theorem mixed_held_limit {N : ℕ} (hN : 0 < N) (p : B × B) (hne : p.2 ≠ p.1)
    {a : ℝ} (ha : 0 < a) (hu : a < 2)
    {u v : ℕ → ℝ} (hr : ∀ n, u n ∈ Irad) (ht : ∀ n, v n ∈ Irad)
    (lu : Tendsto u atTop (𝓝 1)) (lv : Tendsto v atTop (𝓝 1)) :
    Tendsto (fun n => mixedHeld N a (u n) (v n) p) atTop (𝓝 (heldKernel N a p)) := by
  obtain ⟨z,w⟩ := p
  have he : Tendsto (fun n => (Pstd) (bothAt N a (u n) (v n) z w))
      atTop (𝓝 ((Pstd) (bothAt N a 1 1 z w))) := by
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop (both_meas ..)
      (fun _ => both_meas ..)
    filter_upwards [holds_stable hN z w hne ha hu hr ht lu lv,
      holds_stable hN w z (Ne.symm hne) ha hu ht hr lv lu] with x hx hy
    filter_upwards [hx,hy] with i hi hj
    exact and_congr hi ((holds_swap ..).trans (hj.trans (holds_swap ..)))
  have hm : Tendsto (fun n => u n * v n) atTop (𝓝 1) := by simpa using lu.mul lv
  simp_rw [fun n => mixed_held_eq N a (hr n) (ht n) z w]
  exact ((kernel_limit a (z,w) hne).tendsto.comp hm).mul
    (ENNReal.tendsto_toReal (measure_ne_top _ _ ) |>.comp he)

end DiskDet.TripleAction

end
end

/-! ## KernelDomination -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdBarrierPairLawInKernelDomination : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountBarrierPairLawInKernelDomination : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

/-! An integrable majorant for the two-point functions of the retained
densities. The two cutoff radii can approach one at unrelated speeds. -/
def resolution (r t : ℝ) (z w : B) := max ‖w.val-z.val‖ (1-r*t)

theorem gap_control {r t : ℝ} (hr : r ∈ Irad) (ht : t ∈ Irad)
    (z w : B) : resolution r t z w / 2 ≤ ‖w.val - ((r*t : ℝ) : ℂ)*z.val‖ := by
  have h := norm_sub_norm_le w.val (((r*t : ℝ) : ℂ)*z.val)
  rw [w.property,radial_norm (mul_nonneg hr.1 ht.1)] at h
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),resolution,max_le_iff]
  constructor
  · linarith [chord_bound (mul_nonneg hr.1 ht.1) z w]
  · linarith [norm_nonneg (w.val - ((r*t : ℝ) : ℂ)*z.val)]

theorem coarse_cov {r : ℝ} (hr : r ∈ Irad) (j : ℕ) (z w : B)
    (h : 1-r ≤ Real.exp (-(j:ℝ))) (hd : ‖w.val-z.val‖ ≤ Real.exp (-(j:ℝ))) :
    2*j - 4 ≤ K (ray r z) (pt j w) := by
  let u := r * radiusAt j
  have h1 : u ≤ 1 := mul_le_one₀ hr.2.le (r_nonneg j) (r_lt j).le
  have h2 : 0 < 1-u := sub_pos.mpr ((mul_le_of_le_one_left (r_nonneg j) hr.2.le).trans_lt (r_lt j))
  have h3 : 1-u ≤ 2 * Real.exp (-(j:ℝ)) := by
    unfold u
    nlinarith [r_time j,mul_nonneg (sub_nonneg.mpr hr.2.le) (sub_nonneg.mpr (r_lt j).le),
      mul_le_of_le_one_left (r_nonneg j) (r_lt j).le]
  have h4 := norm_sub_norm_le w.val ((u:ℂ)*z.val)
  rw [w.property,radial_norm (show 0 ≤ u from mul_nonneg hr.1 (r_nonneg j))] at h4
  have h5 := norm_sub_le_norm_sub_add_norm_sub w.val z.val ((u:ℂ)*z.val)
  rw [← one_sub_mul,← Complex.ofReal_one,← Complex.ofReal_sub,norm_mul,z.property,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h1)] at h5
  have hl := Real.log_le_log (h2.trans_le h4) (show ‖w.val - (u:ℂ)*z.val‖ ≤
    3 * Real.exp (-(j:ℝ)) by linarith)
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at hl
  rw [K,ray,pt,chord]
  unfold u at hl
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]

theorem held_barrier {r t a : ℝ} (hr : r ∈ Irad) (ht : t ∈ Irad)
    (ha : 0 < a) {N j : ℕ} (hj : N ≤ j) (z w : B)
    (hp : K (ray r z) (ray t w) ≤ 2*j+4)
    (hk : 2*j-4 ≤ K (ray r z) (pt j z)) (hl : 2*j-4 ≤ K (ray t w) (pt j z)) :
    mixedHeld N a r t (z,w) ≤ Real.exp (pairRate a*j + 3*a^2/4*4) := by
  have h := barrier_pair (ray_lt hr z) (ray_lt ht w) (pt_lt j z) ha (pt_diag j z) hp hk hl
  apply (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp
  unfold mixedHeld
  rw [ofReal_integral_eq_lintegral_ofReal (held_int N a hr ht z w)
    (ae_of_all _ fun _ => mul_nonneg (held_nonneg ..) (held_nonneg ..))]
  refine le_trans ?_ h
  apply lintegral_mono_ae
  filter_upwards [regular_ae] with x hx
  by_cases h : below N (pathAt z x)
  · have e := h j hj
    unfold pathAt at e
    rw [obs_eq hx (pt_lt _ _)] at e
    rw [if_pos e,← approx_point hr a z hx,← approx_point ht a w hx]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul (held_le ..) (held_le ..) (held_nonneg ..)
      (Real.exp_pos _).le)
  · simp [held,h]

def farCap (a : ℝ) (N : ℕ) := Real.exp (a^2/2 * (N + Real.log 2))

theorem mixed_dominate (N : ℕ) {a r t : ℝ} (ha : 0 < a) (hu : a < 2)
    (hr : r ∈ Irad) (ht : t ∈ Irad) (p : B × B) (hne : p.2 ≠ p.1) :
    ‖mixedHeld N a r t p‖ ≤ major a p + farCap a N := by
  obtain ⟨z,w⟩ := p
  have hd := norm_sub_pos_iff.mpr (mt Subtype.ext (show w ≠ z from hne))
  let d := resolution r t z w
  have he : ‖w.val - z.val‖ ≤ d := le_max_left _ _
  have hp := hd.trans_le he
  have hg := Real.log_le_log (half_pos hp) (gap_control hr ht z w)
  rw [Real.log_div hp.ne' (by norm_num)] at hg
  rw [Real.norm_of_nonneg (mixed_pos ..)]
  by_cases hc : d ≤ Real.exp (-(N:ℝ))
  · let j := ⌊-Real.log d⌋₊
    have hn : (N:ℝ) ≤ -Real.log d := by linarith [(Real.log_le_iff_le_exp hp).mpr hc]
    have hj := Nat.floor_le (le_trans (Nat.cast_nonneg N) hn)
    have hsmall : d ≤ Real.exp (-(j:ℝ)) := (Real.log_le_iff_le_exp hp).mp (by
      change (j:ℝ) ≤ _ at hj
      linarith)
    have hk : K (ray r z) (ray t w) ≤ 2*j+4 := by
      rw [K,ray,ray,chord]
      have h' : -Real.log d < (j:ℝ)+1 := Nat.lt_floor_add_one _
      change Real.log d - _ ≤ _ at hg
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have he' : 1-r*t ≤ d := le_max_right _ _
    have h₁ : 1-r ≤ Real.exp (-(j:ℝ)) := by
      linarith [mul_le_of_le_one_right hr.1 ht.2.le]
    have h₂ : 1-t ≤ Real.exp (-(j:ℝ)) := by
      linarith [mul_le_of_le_one_left ht.1 hr.2.le]
    refine le_trans (held_barrier hr ht ha (Nat.le_floor hn) z w hk
      (coarse_cov hr j z z h₁ (by simp [(Real.exp_pos _).le]))
      (coarse_cov ht j w z h₂ (by rw [norm_sub_rev];exact he.trans hsmall))) ?_
    refine le_add_of_le_of_nonneg ?_ (Real.exp_pos _).le
    have hpos := (rates ha hu).2.1
    simp only [major,kernel,Complex.ofReal_one,one_mul,← Real.exp_add,Real.exp_le_exp,
      Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2*pairRate a)]
    have h' : (j:ℝ) ≤ -Real.log ‖w.val-z.val‖ :=
      hj.trans (neg_le_neg (Real.log_le_log hd he))
    linarith [mul_le_mul_of_nonneg_left h' hpos.le]
  · refine le_add_of_nonneg_of_le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) ?_
    rw [mixed_held_eq _ _ hr ht]
    have hb : ((Pstd) (bothAt N a r t z w)).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
    refine le_trans (mul_le_of_le_one_right (Real.exp_pos _).le hb) ?_
    unfold kernel farCap
    apply Real.exp_le_exp.mpr
    have h1 := (Real.lt_log_iff_exp_lt hp).mpr (lt_of_not_ge hc)
    change Real.log d - _ ≤ _ at hg
    linarith [mul_le_mul_of_nonneg_left (h1.le.trans (sub_le_iff_le_add.mp hg)) (sq_nonneg a)]

end DiskDet.TripleAction

end
end

/-! ## TruncatedMoments -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 140000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdRadialBarrierLimit : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountRadialBarrierLimit : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

/-! For fixed starting scale N the retained masses are Cauchy in L².
Only the energy with exponent a - a²/4 is used. -/
open scoped InnerProductSpace
def retained (μ : Measure B) (N : ℕ) (a r : ℝ) (x : Ω) :=
  ∫ z, held N a r z x ∂μ

theorem held_joint (N : ℕ) (a r t : ℝ) : Measurable (fun q : (B × B) × Ω =>
    held N a r q.1.1 q.2 * held N a t q.1.2 q.2) := by
  have hf : Measurable (fun q : (B × B) × Ω => (q.1.1, q.2)) := by fun_prop
  have hg : Measurable (fun q : (B × B) × Ω => (q.1.2, q.2)) := by fun_prop
  have h := ((held_meas N a r).comp hf).mul ((held_meas N a t).comp hg)
  simp only [Function.comp_def] at h
  exact h

variable (μ : Measure B) [IsFiniteMeasure μ] [NoAtoms μ]
  {N : ℕ} {a : ℝ} (ha : 0 < a) (hu : a < 2) (hen : Integrable (major a) (μ.prod μ))

include ha hu hen

theorem retained_mixed (N : ℕ) {r t : ℝ} (hr : r ∈ Irad) (ht : t ∈ Irad) :
    Integrable (fun x => retained μ N a r x * retained μ N a t x) Pstd ∧
    (∫ x, retained μ N a r x * retained μ N a t x ∂Pstd) =
      ∫ p, mixedHeld N a r t p ∂μ.prod μ := by
  let F := fun (p : B × B) (x : Ω) => held N a r p.1 x * held N a t p.2 x
  have hm : Measurable (Function.uncurry F) := held_joint N a r t
  have hint : Integrable (Function.uncurry F) ((μ.prod μ).prod Pstd) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).2
    constructor
    · exact ae_of_all _ fun p => held_int N a hr ht p.1 p.2
    · have hn : ∀ p x, ‖F p x‖ = F p x := fun _ _ =>
        Real.norm_of_nonneg (mul_nonneg (held_nonneg ..) (held_nonneg ..))
      simp only [Function.uncurry_apply_pair, hn]
      apply (hen.add (integrable_const (farCap a N))).mono' hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      filter_upwards [offDiagonal μ] with p hp
      exact mixed_dominate N ha hu hr ht p hp
  have hp : ∀ x, (∫ p, F p x ∂μ.prod μ) = retained μ N a r x * retained μ N a t x :=
    fun x => integral_prod_mul (fun z => held N a r z x) (fun z => held N a t z x)
  constructor
  · exact hint.integral_prod_right.congr (ae_of_all _ hp)
  · refine (integral_congr_ae (ae_of_all _ fun x => (hp x).symm)).trans ?_
    exact (integral_integral_swap (f := F) hint).symm

theorem retained_limit (hN : 0 < N)
    {u v : ℕ → ℝ} (hr : ∀ n, u n ∈ Irad) (ht : ∀ n, v n ∈ Irad)
    (lu : Tendsto u atTop (𝓝 1)) (lv : Tendsto v atTop (𝓝 1)) :
    Tendsto (fun n => ∫ x, retained μ N a (u n) x * retained μ N a (v n) x ∂Pstd) atTop
      (𝓝 (∫ p, heldKernel N a p ∂μ.prod μ)) := by
  simp_rw [fun n => (retained_mixed μ ha hu hen N (hr n) (ht n)).2]
  apply tendsto_integral_of_dominated_convergence
    (fun p => major a p + farCap a N)
    (fun n => (held_joint N a (u n) (v n)).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
    (hen.add (integrable_const _))
  · intro n
    filter_upwards [offDiagonal μ] with p hp
    exact mixed_dominate N ha hu (hr n) (ht n) p hp
  · filter_upwards [offDiagonal μ] with p hp
    exact mixed_held_limit hN p hp ha hu hr ht lu lv

theorem retained_two (N : ℕ) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) : MemLp (retained μ N a r) 2 Pstd := by
  have hm : StronglyMeasurable (retained μ N a r) :=
    (held_meas N a r).stronglyMeasurable.integral_prod_left'
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  simpa only [sq] using (retained_mixed μ ha hu hen N hr hr).1

def retainedL2 (N : ℕ) (r : ℝ) (hr : r ∈ Set.Ico (0 : ℝ) 1) : Lp ℝ 2 Pstd :=
  (retained_two μ ha hu hen N hr).toLp (retained μ N a r)

theorem inner_retained (N : ℕ) {r t : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    ⟪retainedL2 μ ha hu hen N r hr, retainedL2 μ ha hu hen N t ht⟫_ℝ =
    ∫ x, retained μ N a r x * retained μ N a t x ∂Pstd := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(retained_two μ ha hu hen N hr).coeFn_toLp, (retained_two μ ha hu hen N ht).coeFn_toLp] with x hx hy
  unfold retainedL2
  rw [hx, hy]
  simp [RCLike.inner_apply, mul_comm]

theorem retained_dist (hN : 0 < N) {u v : ℕ → ℝ} (huv : ∀ n, u n ∈ Set.Ico (0 : ℝ) 1)
    (hv : ∀ n, v n ∈ Set.Ico (0 : ℝ) 1)
    (lu : Tendsto u atTop (𝓝 1)) (lv : Tendsto v atTop (𝓝 1)) :
    Tendsto (fun n => dist (retainedL2 μ ha hu hen N (u n) (huv n)) (retainedL2 μ ha hu hen N (v n) (hv n)))
      atTop (𝓝 0) := by
  have h := (((retained_limit μ ha hu hen hN huv huv lu lu).sub (retained_limit μ ha hu hen hN huv hv lu lv)).sub
    (retained_limit μ ha hu hen hN hv huv lv lu)).add (retained_limit μ ha hu hen hN hv hv lv lv)
  have h2 : Tendsto (fun n => ‖retainedL2 μ ha hu hen N (u n) (huv n) - retainedL2 μ ha hu hen N (v n) (hv n)‖ ^ 2)
      atTop (𝓝 0) := by
    simp_rw [← real_inner_self_eq_norm_sq, inner_sub_sub_self, inner_retained]
    simpa only [sub_self, zero_sub, neg_add_cancel] using h
  simpa only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h2.sqrt


end DiskDet.TripleAction

end
end

/-! ## RadialMassError -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 160000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdTruncatedMoments : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountTruncatedMoments : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

/-! Quantitative L¹ comparison between the original and retained masses. -/

theorem one_le_two (f g : Lp ℝ 1 Pstd) (F G : Lp ℝ 2 Pstd)
    (hf : (⇑f) =ᵐ[Pstd] F) (hg : (⇑g) =ᵐ[Pstd] G) :
    dist f g ≤ dist F G := by
  rw [dist_eq_norm,dist_eq_norm,Lp.norm_def,Lp.norm_def]
  have he : ⇑(f-g) =ᵐ[Pstd] ⇑(F-G) :=
    (Lp.coeFn_sub _ _).trans ((hf.sub hg).trans (Lp.coeFn_sub _ _).symm)
  rw [eLpNorm_congr_ae he]
  exact ENNReal.toReal_mono (Lp.memLp (F-G)).2.ne
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (Lp.aestronglyMeasurable _))

variable (μ : Measure B) [IsFiniteMeasure μ]

theorem mass_int (a : ℝ) {r : ℝ} (hr : r ∈ Irad) :
    Integrable (mass μ a r) Pstd := (integrable_approx μ a hr).integral_prod_right

theorem held_product_int (a : ℝ) {r : ℝ} (hr : r ∈ Irad) (N : ℕ) :
    Integrable (Function.uncurry (held N a r)) (μ.prod Pstd) := by
  apply (integrable_approx μ a hr).mono' (held_meas _ _ _).aestronglyMeasurable
  exact ae_of_all _ fun p => (Real.norm_of_nonneg (held_nonneg N a r p.1 p.2)).le.trans
    (held_le ..)

theorem retained_int (a : ℝ) {r : ℝ} (hr : r ∈ Irad) (N : ℕ) :
    Integrable (retained μ N a r) Pstd := (held_product_int μ a hr N).integral_prod_right

def rawOne (a r : ℝ) (hr : r ∈ Irad) := (mass_int μ a hr).toL1 _
def keptOne (N : ℕ) (a r : ℝ) (hr : r ∈ Irad) := (retained_int μ a hr N).toL1 _

theorem compare_one {a r : ℝ} (ha : 0 < a) (hu : a < 2) (hr : r ∈ Irad) (N : ℕ)
    (hN : tailLoss a N ≠ ∞) :
    dist (rawOne μ a r hr) (keptOne μ N a r hr) ≤ μ.real univ * (tailLoss a N).toReal := by
  let F := fun z x => approx a r z x - held N a r z x
  have hi : Integrable (Function.uncurry F) (μ.prod Pstd) :=
    (integrable_approx μ a hr).sub (held_product_int μ a hr N)
  rw [L1.dist_eq_integral_dist]
  have he : ∀ᵐ x ∂Pstd, dist (rawOne μ a r hr x) (keptOne μ N a r hr x) =
      ∫ z, F z x ∂μ := by
    filter_upwards [(mass_int μ a hr).coeFn_toL1,(retained_int μ a hr N).coeFn_toL1,
      (integrable_approx μ a hr).prod_left_ae,(held_product_int μ a hr N).prod_left_ae]
      with x hx hy h₁ h₂
    unfold rawOne keptOne
    have hl : retained μ N a r x ≤ mass μ a r x := integral_mono h₂ h₁ (fun z => held_le N a r z x)
    rw [hx,hy,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hl)]
    exact (integral_sub h₁ h₂).symm
  rw [integral_congr_ae he,← integral_integral_swap (f := F) hi]
  conv_rhs => rw [← smul_eq_mul,← integral_const]
  apply integral_mono_ae hi.integral_prod_left (integrable_const _)
  filter_upwards [hi.prod_right_ae] with z hz
  change (∫ x, approx a r z x - held N a r z x ∂Pstd) ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x => sub_nonneg.mpr (held_le N a r z x)) hz.aestronglyMeasurable]
  exact ENNReal.toReal_mono hN (ray_loss hr ha hu N z)

end DiskDet.TripleAction

end
end

/-! ## SubcriticalMass -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdRadialMassError : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountRadialMassError : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

/-! L¹ convergence of the radial mass for all subcritical parameters and
finite diffuse reference measures of finite truncated energy. -/
variable (μ : Measure B) [IsFiniteMeasure μ] [NoAtoms μ] {a : ℝ}
    (ha : 0 < a) (hu : a < 2) (hen : Integrable (major a) (μ.prod μ))

include ha hu hen

theorem raw_dist {u v : ℕ → ℝ} (hr : ∀ n, u n ∈ Irad) (ht : ∀ n, v n ∈ Irad)
    (lu : Tendsto u atTop (𝓝 1)) (lv : Tendsto v atTop (𝓝 1)) :
    Tendsto (fun n => dist (rawOne μ a (u n) (hr n)) (rawOne μ a (v n) (ht n)))
      atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    exact Eventually.of_forall fun n => hb.trans_le dist_nonneg
  intro ε hε
  have h0 : Tendsto (fun N => μ.real univ * (tailLoss a N).toReal) atTop (𝓝 0) := by
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tail_zero ha hu)).const_mul (μ.real univ)
  obtain ⟨N,hN,hf,he⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (((tail_zero ha hu).eventually (gt_mem_nhds (show (0:ℝ≥0∞)<∞ from ENNReal.zero_lt_top))).and
      (h0.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))))).exists
  have H (r : ℝ) (h : r ∈ Irad) :
      ⇑(keptOne μ N a r h) =ᵐ[Pstd] ⇑(retainedL2 μ ha hu hen N r h) :=
    (retained_int μ a h N).coeFn_toL1.trans (retained_two μ ha hu hen N h).coeFn_toLp.symm
  filter_upwards [(retained_dist μ ha hu hen hN hr ht lu lv).eventually
    (gt_mem_nhds (show 0 < ε/3 by positivity))] with n hn
  have hm := (one_le_two _ _ _ _ (H _ (hr n)) (H _ (ht n))).trans_lt hn
  have h1 := (compare_one μ ha hu (hr n) N hf.ne).trans_lt he
  have h2 := (compare_one μ ha hu (ht n) N hf.ne).trans_lt he
  rw [dist_comm] at h2
  exact (dist_triangle _ (keptOne μ N a _ (hr n)) _).trans_lt
    ((add_lt_add h1 ((dist_triangle _ (keptOne μ N a _ (ht n)) _).trans_lt
      (add_lt_add hm h2))).trans_le (by linarith))

theorem subcritical_L1 :
    ∃ Y : Lp ℝ 1 Pstd, ∀ (v : ℕ → ℝ) (hv : ∀ n, v n ∈ Set.Ico (0 : ℝ) 1),
      Tendsto v atTop (𝓝 1) →
      Tendsto (fun n => rawOne μ a (v n) (hv n)) atTop (𝓝 Y) := by
  obtain ⟨u,hr,lu⟩ := radii_exist
  have hc : CauchySeq (fun n => rawOne μ a (u n) (hr n)) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq, tendsto_iff_seq_tendsto]
    intro s hs
    exact raw_dist μ ha hu hen (fun n => hr (s n).1) (fun n => hr (s n).2)
      (lu.comp (tendsto_fst.comp hs)) (lu.comp (tendsto_snd.comp hs))
  obtain ⟨Y,hY⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨Y, fun v hv lv => ?_⟩
  rw [tendsto_iff_dist_tendsto_zero] at hY ⊢
  have h := (raw_dist μ ha hu hen hv hr lv lu).add hY
  rw [zero_add] at h
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => dist_triangle _ (rawOne μ a (u n) (hr n)) _) h


end DiskDet.TripleAction

end
end

/-! ## RecoverySubcriticalCircle -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdSubcriticalMass : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountSubcriticalMass : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

/-! Weak convergence in probability of the actual radial measures of
equation (chaos), on every sequence r ↑ 1, for the full subcritical interval.
We use the countable test and measurable realization lemmas of RadialWeak. -/
open RadialWeak
local instance subCompact : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1

variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

theorem test_energy (g : C(B, ℝ)) (ha : 0 < a) (hb : a < 2) :
    Integrable (major a) ((base g).prod (base g)) := by
  obtain ⟨_,hp,hl,_⟩ := rates ha hb
  exact (RadialMeasure.energy (a := Real.sqrt (2*pairRate a))
    (by rw [Real.sq_sqrt (by positivity)]; linarith) g).const_mul _

def sub_testLimit (i : ℕ) :=
  (subcritical_L1 (base (test i)) ha hb (test_energy _ ha hb)).choose

theorem sub_test_in_measure (i : ℕ) (v : ℕ → ℝ) (hv : ∀ n, v n ∈ Irad)
    (hl : Tendsto v atTop (𝓝 1)) :
    TendstoInMeasure Pstd (fun n x => value (cutoff a (v n) (hv n) x) (test i)) atTop
      (sub_testLimit ha hb i) := by
  have h := (subcritical_L1 (base (test i)) ha hb (test_energy _ ha hb)).choose_spec v hv hl
  refine (tendstoInMeasure_of_tendsto_Lp h).congr ?_ (EventuallyEq.rfl)
  intro n
  refine (mass_int (base (test i)) a (hv n)).coeFn_toL1.trans ?_
  filter_upwards [regular_ae] with x hx
  exact (pair_cutoff (test i) (test_nonneg i) (hv n) hx).symm

def sub_samples (x : Ω) (j : ℕ) := sub_testLimit ha hb (j+1) x - ‖tests B j‖ * sub_testLimit ha hb 0 x

theorem sub_realized {x : Ω} {μ : ℕ → FiniteMeasure B}
    (ht : ∀ j, Tendsto (fun n => value (μ n) (test j)) atTop (𝓝 (sub_testLimit ha hb j x))) :
    ∃ ρ : FiniteMeasure B, Tendsto μ atTop (𝓝 ρ) ∧
      ∀ j, value ρ (tests B j) = sub_samples ha hb x j := by
  have hm := ht 0
  simp_rw [value_zero] at hm
  have h (j : ℕ) : Tendsto (fun n => value (μ n) (tests B j)) atTop (𝓝 (sub_samples ha hb x j)) := by
    simp_rw [fun n => value_shift (μ n) j]
    exact (ht (j+1)).sub ((ht 0).const_mul _)
  obtain ⟨ρ,hρ⟩ := weak_exists hm h
  refine ⟨ρ,hρ,fun j => ?_⟩
  exact tendsto_nhds_unique (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hρ
    (BoundedContinuousFunction.mkOfCompact (tests B j))) (h j)

open Classical in
def sub_chaos (x : Ω) : FiniteMeasure B :=
  if h : ∃ ρ : FiniteMeasure B, ∀ j, value ρ (tests B j) = sub_samples ha hb x j then
    h.choose else 0

theorem sub_identify {x : Ω} {μ : ℕ → FiniteMeasure B}
    (ht : ∀ j, Tendsto (fun n => value (μ n) (test j)) atTop (𝓝 (sub_testLimit ha hb j x))) :
    Tendsto μ atTop (𝓝 (sub_chaos ha hb x)) := by
  obtain ⟨ρ,hρ,he⟩ := sub_realized ha hb ht
  have hw : ∃ ν : FiniteMeasure B, ∀ j, value ν (tests B j) = sub_samples ha hb x j := ⟨ρ,he⟩
  have hu : hw.choose = ρ := unique_tests fun j => (hw.choose_spec j).trans (he j).symm
  rw [sub_chaos, dif_pos hw, hu]
  exact hρ

theorem sub_weak_subsequence (v : ℕ → ℝ) (hv : ∀ n, v n ∈ Irad)
    (hl : Tendsto v atTop (𝓝 1)) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ᵐ x ∂Pstd,
      Tendsto (fun n => cutoff a (v (u n)) (hv (u n)) x) atTop (𝓝 (sub_chaos ha hb x)) := by
  obtain ⟨u,hu,he⟩ := simultaneous (fun i => sub_test_in_measure ha hb i v hv hl)
  exact ⟨u,hu,he.mono (fun _ hx => sub_identify ha hb hx)⟩

theorem sub_weak_in_probability (v : ℕ → ℝ) (hv : ∀ n, v n ∈ Irad)
    (hl : Tendsto v atTop (𝓝 1)) :
    CriticalLength.InProbability Pstd (fun n => cutoff a (v n) (hv n)) (sub_chaos ha hb) :=
  fun u hu => sub_weak_subsequence ha hb (v ∘ u) (fun n => hv (u n)) (hl.comp hu.tendsto_atTop)


theorem sub_version_exists : ∃ C : Ω → FiniteMeasure B, Measurable C ∧ C =ᵐ[Pstd] sub_chaos ha hb := by
  obtain ⟨u, hu, h⟩ := radii_exist
  obtain ⟨k,_,hk⟩ := sub_weak_subsequence ha hb u hu h
  exact measurable_version (ν := fun n => cutoff a (u (k n)) (hu (k n)))
    (fun n => measurable_cutoff _ _) hk

def sub_limit := (sub_version_exists ha hb).choose

theorem sub_measurable_limit : Measurable (sub_limit ha hb) := (sub_version_exists ha hb).choose_spec.1

theorem sub_converges (v : ℕ → ℝ) (hv : ∀ n, v n ∈ Irad) (hl : Tendsto v atTop (𝓝 1)) :
    CriticalLength.InProbability Pstd (fun n => cutoff a (v n) (hv n)) (sub_limit ha hb) := by
  intro u hu
  obtain ⟨k,hk,he⟩ := sub_weak_in_probability ha hb v hv hl u hu
  refine ⟨k,hk,?_⟩
  filter_upwards [he, (sub_version_exists ha hb).choose_spec.2] with x hx h
  change sub_limit ha hb x = sub_chaos ha hb x at h
  rw [h]
  exact hx



end DiskDet.TripleAction

end
end
