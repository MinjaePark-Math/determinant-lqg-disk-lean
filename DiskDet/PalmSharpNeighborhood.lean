import DiskDet.PalmSharpTight

/-! ## PalmSharpTerminal -/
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
local instance bCountPalmSharpTerminal : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpTerminal : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpTerminal : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpTerminal : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


theorem alive_order {m n : ℕ} {y z : Ω} (h : ∀ i < n, z i ≤ y i) :
    alive m y n ≤ alive m z n := by
  simpa using alive_compare (le_refl (0:ℝ)) m n
    (y := y) (z := z) (fun i hi => by simpa using h i hi)

theorem residue_anti (u : B) (m n : ℕ) {a b : ℝ} (h : a ≤ b) :
    residue u m b n ≤ residue u m a n := by
  apply lintegral_mono
  intro x
  apply ENNReal.ofReal_le_ofReal
  apply alive_order
  intro i _
  unfold drift
  gcongr

theorem small_shift (u : B) {i n : ℕ} (hi : i ≤ n) :
    K (nearProbe u i) (nearProbe u n) ≤ 12*i := by
  by_cases h : i = 0
  · subst i
    simp [nearProbe,gridRead,pt,radiusAt,K]
  have hp : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
  linarith [(abs_le.mp (pair_grid u hi)).2]

theorem terminal_shift (u : B) (m n : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    residue u m d (n+1) ≤
      ∫⁻ x, bias (d/6) (nearProbe u n) x *
        ENNReal.ofReal (alive m (readAt u x) (n+1)) ∂Pstd := by
  have he := tilt_test (nearProbe u) (nearProbe_lt u) (nearProbe_lt u n) (d/6)
    (alive_meas m (n+1)).ennreal_ofReal
  refine le_trans ?_ he.symm.le
  apply lintegral_mono
  intro x
  apply ENNReal.ofReal_le_ofReal
  apply alive_order
  intro i hi
  change obs (nearProbe u i) x + _ ≤ obs (nearProbe u i) x + d*i
  linarith [mul_le_mul_of_nonneg_left (small_shift u (Nat.le_of_lt_succ hi)) hd]

theorem terminal_decay (u : B) (m n : ℕ) {d : ℝ} (hd : 0 ≤ d)
    (hh : d/12 * (fence m n+1) - (d/12)^2*n ≤ -1) :
    residue u m d (n+1) ≤ ENNReal.ofReal (exp (-1)) * residue u m 0 (n+1) := by
  refine (terminal_shift u m n hd).trans ?_
  unfold residue
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  have hz : drift 0 (readAt u x) = readAt u x := by ext i; simp [drift]
  dsimp only
  rw [hz]
  by_cases h : 0 < alive m (readAt u x) (n+1)
  · have ht : obs (nearProbe u n) x < fence m n + 1 := alive_below h (Nat.lt_succ_self n)
    apply mul_le_mul_of_nonneg_right _ (zero_le _)
    rw [bias,near_diag,HalfPlane.tilt]
    apply ENNReal.ofReal_le_ofReal
    apply exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left ht.le hd]
  rw [ENNReal.ofReal_of_nonpos (not_lt.mp h),mul_zero,mul_zero]

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpScale -/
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
local instance bCountPalmSharpScale : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpScale : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpScale : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpScale : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


theorem sqrt_grows : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop := by
  simp_rw [sqrt_eq_rpow]
  exact (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp tendsto_natCast_atTop_atTop

theorem fence_sqrt (m : ℕ) : ∀ᶠ n : ℕ in atTop, fence m n + 1 ≤ √(n:ℝ) := by
  have he := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).bound
    (by norm_num : (0:ℝ)<1/4)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually he,eventually_ge_atTop 1,
    sqrt_grows.eventually (eventually_ge_atTop (2*((m:ℝ)+7)))] with n h hn hm
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hq : log (n:ℝ) ≤ 1/4 * √(n:ℝ) := by
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (log_nonneg hp),
      abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^(1/2:ℝ)),← sqrt_eq_rpow] at h
    exact h
  have hl := log_le_log (show 0 < (n:ℝ)+1 by positivity) (by linarith : (n:ℝ)+1 ≤ 2*n)
  rw [log_mul (by norm_num) (by positivity)] at hl
  unfold fence slack
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem absorb_exp {p b : ℝ≥0∞} (hf : p ≠ ∞)
    (h : p ≤ ENNReal.ofReal (exp (-1)) * p + b) : p ≤ 2*b := by
  have he : ENNReal.ofReal (exp (-1)) + ENNReal.ofReal (exp (-1)) ≤ 1 := by
    rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
    apply ENNReal.ofReal_le_one.mpr
    rw [← two_mul,exp_neg,← div_eq_mul_inv]
    exact (div_le_iff₀ (exp_pos _)).mpr (by linarith [add_one_le_exp 1])
  apply (ENNReal.add_le_add_iff_left hf).mp
  refine (add_le_add h h).trans ?_
  rw [add_add_add_comm,← add_mul,two_mul]
  exact add_le_add (mul_le_of_le_one_left (zero_le _) he) le_rfl

theorem shrink_at_depth (m : ℕ) : ∀ᶠ n : ℕ in atTop,
    24 / √(n:ℝ) ≤ 1/64 ∧
    (24 / √(n:ℝ))/12 * (fence m n + 1) - ((24 / √(n:ℝ))/12)^2*n ≤ -1 := by
  filter_upwards [fence_sqrt m,sqrt_grows.eventually (eventually_ge_atTop 1536)] with n he hn
  have hp : 0 < √(n:ℝ) := by linarith
  have ht : ((24 / √(n:ℝ))/12)^2 * n = 4 := by
    field_simp
    nlinarith [sq_sqrt (show 0 ≤ (n:ℝ) by positivity)]
  rw [ht]
  refine ⟨(div_le_iff₀ hp).mpr (by linarith),?_⟩
  have h : (24 / √(n:ℝ))/12 * (fence m n+1) ≤ 2 := by
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (24 / √(n:ℝ))/12)).trans ?_
    field_simp
    norm_num
  linarith

theorem survival_two (m : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ᶠ n : ℕ in atTop, ∀ u : B, ∀ d : ℝ, 0 ≤ d → d ≤ 1/64 →
      residue u m (-d) (n+1) ≤ ENNReal.ofReal (d+1/√(n:ℝ)) * C := by
  obtain ⟨C,hf,hc⟩ := expenses m
  refine ⟨ENNReal.ofReal 6144 * C, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf,?_⟩
  filter_upwards [shrink_at_depth m] with n hh u d hd hd'
  let s := 24/√(n:ℝ)
  have hs : 0 ≤ s := by unfold s; positivity
  let A := ∑ i ∈ Finset.range (n+1), expense u m i
  have he : residue u m 0 (n+1) ≤ 2 * (ENNReal.ofReal (128*s) * A) := by
    apply absorb_exp (ne_top_of_le_ne_top ENNReal.one_ne_top (residue_le _ _ _ _))
    exact ((residue_anti u m _ (neg_nonpos.mpr hs)).trans
      (compare_residue u m hs hh.1 _)).trans (add_le_add (terminal_decay u m n hs hh.2) le_rfl)
  refine (compare_residue u m hd hd' _).trans ((add_le_add
    ((residue_anti u m _ hd).trans he) (le_refl _)).trans ?_)
  rw [← mul_assoc,← add_mul,← mul_assoc]
  refine mul_le_mul ?_ (hc u _) (zero_le _) (zero_le _)
  rw [← show ENNReal.ofReal 2 = 2 by norm_num,← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold s
  simp only [div_eq_mul_inv]
  linarith

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpRadial -/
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
local instance bCountPalmSharpRadial : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpRadial : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpRadial : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpRadial : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


def softRoot (m n : ℕ) (d : ℝ) (p : B × Ω) :=
  ENNReal.ofReal (alive m (drift (-d) (fun j => readNet p j)) (n+1))

theorem soft_meas (m n : ℕ) (d : ℝ) : Measurable (softRoot m n d) :=
  (alive_meas _ _).ennreal_ofReal.comp
    (measurable_pi_lambda _ fun j => (readNet_meas j).add_const _)

theorem soft_seen (m n : ℕ) (d : ℝ) (z : B) :
    (∫⁻ x, softRoot m n d (netProbes.seen (x,z)) ∂Pstd) = residue z m (-d) (n+1) := by
  have he (x : Ω) : (fun j => readNet (netProbes.seen (x,z)) j) = readAt z x := by
    funext j
    simp only [readNet,Probes.seen,netProbes,Nat.unpair_pair]
    rfl
  simp only [softRoot,he,residue]

theorem soft_clear {a : ℝ} (ha : 0 < a) (hb : a ≤ 2) {m n : ℕ}
    {r : ℝ} (hr : radiusAt n ≤ r) (hr' : r ≤ 1) {x : Ω} (hx : x ∈ goodGrid m) (z : B) :
    softRoot m n (2-a) (netProbes.cleared a r (x,z)) = 1 := by
  unfold softRoot
  rw [alive_full,ENNReal.ofReal_one]
  intro j hj
  have hh := passNet_clear ha hb ((r_mono (Nat.le_of_lt_succ hj)).trans hr) hr' hx z
  have he : readNet (netProbes.cleared a r (x,z)) j ≤ fence m j + (2-a)*j := hh j le_rfl
  unfold drift
  linarith

theorem radial_bound (m : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ᶠ n : ℕ in atTop, ∀ {a : ℝ}, 0 < a → a ≤ 2 → 2-a ≤ 1/64 →
      ∀ {r : ℝ} (hr : r ∈ Irad), radiusAt n ≤ r →
      (∫⁻ x in goodGrid m, sizeOfChaos (cutoff a r hr) x ∂Pstd) ≤
        ENNReal.ofReal (2-a+1/√(n:ℝ)) * C := by
  obtain ⟨C,hf,ht⟩ := survival_two m
  refine ⟨C,hf,?_⟩
  filter_upwards [ht] with n hn a ha hb hd r hr hl
  let F := softRoot m n (2-a)
  have hm : Measurable F := soft_meas _ _ _
  have hh : (∫⁻ z, ∫⁻ x, F (netProbes.seen (x,z)) ∂Pstd ∂mCircle) ≤
      ENNReal.ofReal (2-a+1/√(n:ℝ))*C := by
    refine le_trans (b := ∫⁻ _ : B, ENNReal.ofReal (2-a+1/√(n:ℝ))*C ∂mCircle)
      (lintegral_mono ?_) (by simp)
    intro z
    exact (soft_seen m n (2-a) z).le.trans (hn z _ (sub_nonneg.mpr hb) hd)
  rw [← lintegral_prod_symm (fun p => F (netProbes.seen p))
    (hm.comp netProbes.seen_meas).aemeasurable,← netProbes.rooted_cutoff a hr hm] at hh
  rw [← lintegral_indicator (goodGrid_meas m)]
  refine (lintegral_mono ?_).trans hh
  intro x
  by_cases hx : x ∈ goodGrid m
  · rw [indicator_of_mem hx]
    have he (z : B) : F (netProbes.cleared a r (x,z)) = 1 :=
      soft_clear ha hb hl hr.2.le hx z
    simp only [he,lintegral_const,one_mul,sizeOfChaos,le_refl]
  rw [indicator_of_notMem hx]
  exact zero_le _

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpCutoff -/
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
local instance bCountPalmSharpCutoff : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpCutoff : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpCutoff : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpCutoff : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


theorem radial_tight {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ n : ℕ in atTop, ∀ {a : ℝ}, 0 < a → a ≤ 2 → 2-a ≤ 1/64 →
      ∀ {r : ℝ} (hr : r ∈ Irad), radiusAt n ≤ r →
      Pstd {x | (N:ℝ≥0∞) * ENNReal.ofReal (2-a+1/√(n:ℝ)) ≤
        sizeOfChaos (cutoff a r hr) x} ≤ ε := by
  have hp : 0 < ε/2 := ENNReal.div_pos hε.ne' (by simp)
  obtain ⟨m,hm⟩ := (ENNReal.tendsto_nhds_zero.mp outside_grid _ hp).exists
  obtain ⟨C,hf,hc⟩ := radial_bound m
  obtain ⟨N,_,hn⟩ := ENNReal.exists_nat_pos_mul_gt hp.ne' hf
  refine ⟨N,?_⟩
  filter_upwards [hc,eventually_gt_atTop 0] with n h hi a ha hb hd r hr hl
  let f := sizeOfChaos (cutoff a r hr)
  let b := ENNReal.ofReal (2-a+1/√(n:ℝ))
  let E := {x | N*b ≤ f x}
  have he : MeasurableSet E := measurableSet_le measurable_const (size_meas (measurable_cutoff a hr))
  have hbound := (mul_meas_ge_le_lintegral (μ := (Pstd).restrict (goodGrid m))
    (size_meas (measurable_cutoff a hr)) ((N:ℝ≥0∞)*b)).trans (h ha hb hd hr hl)
  have ht : Pstd (E ∩ goodGrid m) ≤ ε/2 := by
    rw [← Measure.restrict_apply he]
    have hpos : 0 < b := ENNReal.ofReal_pos.mpr (add_pos_of_nonneg_of_pos (sub_nonneg.mpr hb)
      (by positivity))
    change ↑N * b * ((Pstd).restrict (goodGrid m)) E ≤ b * C at hbound
    rw [mul_comm (N:ℝ≥0∞),mul_assoc] at hbound
    have he' := mul_le_mul_of_nonneg_left hbound (zero_le b⁻¹)
    have hh : b⁻¹ * b = 1 := ENNReal.inv_mul_cancel hpos.ne' ENNReal.ofReal_ne_top
    change b⁻¹ * (b * _) ≤ b⁻¹ * (b * C) at he'
    simp only [← mul_assoc b⁻¹ b,hh,one_mul] at he'
    exact le_of_not_gt fun h' => hn.not_ge ((mul_le_mul_of_nonneg_left h'.le (zero_le _)).trans he')
  have hj : E ⊆ E ∩ goodGrid m ∪ (goodGrid m)ᶜ :=
    fun x h' => (em (x ∈ goodGrid m)).imp_left fun hx => ⟨h',hx⟩
  exact (measure_mono hj).trans ((measure_union_le _ _).trans
    ((add_le_add ht hm).trans (ENNReal.add_halves _).le))

theorem below_radial_scale {a r : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i ≤ 2)
    (h : Tendsto a atTop (𝓝 2)) (hr : ∀ i, r i ∈ Irad)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hl : ∀ᶠ i in atTop, radiusAt (k i) ≤ r i) {d : ℕ → ℝ≥0}
    (hd : Tendsto (fun i => (d i:ℝ) * (2-a i+1/√(k i:ℝ))) atTop (𝓝 0)) :
    CriticalLength.InProbability Pstd (fun i x => d i • cutoff (a i) (r i) (hr i) x) (fun _ => 0) := by
  apply vanish_of_grid
  · intro i
    suffices Measurable (fun x => ((d i • cutoff (a i) (r i) (hr i) x : FiniteMeasure B) : Measure B))
      from this.subtype_mk
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have hu := (Measure.measurable_coe hs).comp
      (measurable_subtype_coe.comp (measurable_cutoff (a i) (hr i)))
    exact (measurable_const (a := (d i:ℝ≥0∞))).mul hu
  intro m
  obtain ⟨C,hf,hc⟩ := radial_bound m
  have ht := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hd) (Or.inr hf)
  rw [ENNReal.ofReal_zero,zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [h.eventually (le_mem_nhds (by norm_num : (2:ℝ)-1/64 < 2)),hl,
    hk.eventually hc] with i hi hi' he
  change (∫⁻ x in goodGrid m, (d i:ℝ≥0∞) * sizeOfChaos (cutoff (a i) (r i) (hr i)) x ∂Pstd) ≤ _
  rw [lintegral_const_mul _ (size_meas (measurable_cutoff _ _)),
    ENNReal.ofReal_mul (NNReal.coe_nonneg _),ENNReal.ofReal_coe_nnreal,mul_assoc]
  exact mul_le_mul_of_nonneg_left (he (ha i) (hb i) (by linarith) (hr i) hi') (zero_le _)

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpPeaks -/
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
local instance bCountPalmSharpPeaks : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpPeaks : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpPeaks : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpPeaks : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


theorem grid_shell (n i : ℕ) : gridRead n i ∈ shell n := by
  have hw : gridRead n i ∈ D := mem_ball_zero_iff.mpr (pt_lt _ _)
  have h := K_depth hw
  unfold gridRead at h
  rw [pt_diag] at h
  exact ⟨hw,by unfold gridRead; linarith,by unfold gridRead; linarith⟩

theorem tilt_meas_at (w : ℂ) : Measurable (tilted w) :=
  (bias_meas _ _).mul (((obs_meas w).sub measurable_const).abs.neg.exp.ennreal_ofReal)

def peakConst (m : ℕ) := exp ((4*log 2 + m + 10)/64) *
  (constantRate m^3 + 7 * exp 13)

theorem peak_estimate (m : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ w ∈ shell n,
    ENNReal.ofReal (price m n) * (∫⁻ x in goodGrid m, tilted w x ∂Pstd) ≤
      ENNReal.ofReal (peakConst m * (n:ℝ)^(-19/16:ℝ)) := by
  filter_upwards [eventual_cube m,eventually_ge_atTop 1] with n h hn w hw
  obtain ⟨u,he⟩ := pick_ray w
  have hp : 0 ≤ constantRate m := by unfold constantRate; positivity
  have ha := (ballot_comparison u hw he m).trans
    (add_le_add (h u) (add_le_add (error_strong _) (add_le_add (error_strong _) (error_strong _))))
  have hb := slack_power hn
  refine (mul_le_mul (ENNReal.ofReal_le_ofReal (price_le m hn))
    ((tilted_estimate m u hw he).trans (add_le_add ha le_rfl)) (zero_le _) (zero_le _)).trans ?_
  rw [envelope,← ENNReal.ofReal_pow (by positivity),mul_pow,← Real.rpow_mul_natCast (by positivity),
    show (-5/12:ℝ) * (↑(3:ℕ):ℝ) = -5/4 by norm_num]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [show (-19/16:ℝ) = 1/16 + (-5/4) by norm_num,rpow_add (by positivity : 0 < (n:ℝ))]
  unfold peakConst
  have hc := mul_le_mul_of_nonneg_left hb (exp_pos 13).le
  rw [mul_mul_mul_comm (exp _) (_ + _) _ _]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [mul_le_mul_of_nonneg_right (one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 13))
    (exp_pos (-slack n)).le]

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpHigh -/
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
local instance bCountPalmSharpHigh : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpHigh : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpHigh : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpHigh : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


def gridHigh (n : ℕ) := {x : Ω | ∃ i : Fin (gridSize n),
  2*(n:ℝ)-slack n/64 ≤ obs (gridRead n i) x}

theorem gridHigh_meas (n : ℕ) : MeasurableSet (gridHigh n) := by
  simp only [gridHigh,setOf_exists]
  exact MeasurableSet.iUnion fun _ => measurableSet_le measurable_const (obs_meas _)

theorem high_point (m n : ℕ) {x : Ω} (h : x ∈ gridHigh n) :
    1 ≤ ENNReal.ofReal (exp (-(n:ℝ))) *
      ∑ i : Fin (gridSize n), ENNReal.ofReal (price m n) * tilted (gridRead n i) x := by
  obtain ⟨i,hi⟩ := h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun i : Fin (gridSize n) => ENNReal.ofReal (price m n) * tilted (gridRead n i) x)
    (fun _ _ => zero_le _) (Finset.mem_univ i)) (zero_le _))
  unfold price tilted bias HalfPlane.tilt gridRead
  unfold gridRead at hi
  dsimp only
  rw [pt_diag,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,
    ← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  apply ENNReal.one_le_ofReal.mpr
  apply one_le_exp_iff.mpr
  have hs : 0 ≤ slack n := by
    unfold slack
    exact mul_nonneg (by norm_num) (log_nonneg (by simp))
  rcases le_total 0 (obs (pt n (gridPt n i)) x - 2*(n:ℝ)) with h|h
  · rw [abs_of_nonneg h]; linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [abs_of_nonpos h]; linarith [Nat.cast_nonneg (α := ℝ) m]

theorem high_estimate (m : ℕ) : ∀ᶠ n : ℕ in atTop,
    ((Pstd).restrict (goodGrid m)) (gridHigh n) ≤
      ENNReal.ofReal ((2*π+2)*peakConst m * (n:ℝ)^(-19/16:ℝ)) := by
  filter_upwards [peak_estimate m] with n h
  rw [← lintegral_indicator_one (gridHigh_meas n)]
  refine le_trans (b := ∫⁻ x in goodGrid m, ENNReal.ofReal (exp (-(n:ℝ))) *
    ∑ i : Fin (gridSize n), ENNReal.ofReal (price m n) * tilted (gridRead n i) x ∂Pstd)
    (lintegral_mono ?_) ?_
  · intro x
    by_cases hx : x ∈ gridHigh n
    · rw [indicator_of_mem hx]
      exact high_point m n hx
    rw [indicator_of_notMem hx]; exact zero_le _
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finset_sum _ (fun _ _ => measurable_const.mul (tilt_meas_at _))]
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun (i : Fin (gridSize n)) _ => h _ (grid_shell n i))) (zero_le _)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),← ENNReal.ofReal_mul (exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have hp : 0 ≤ peakConst m := by unfold peakConst constantRate; positivity
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (grid_count n)
    (by positivity)) (exp_pos _).le).trans ?_
  rw [← mul_assoc,← mul_assoc (exp _) (2*π+2),mul_right_comm (exp _) (2*π+2),← exp_add,neg_add_cancel,exp_zero,one_mul,← mul_assoc]

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpMaximum -/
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
local instance bCountPalmSharpMaximum : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpMaximum : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpMaximum : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpMaximum : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


theorem high_sum (m : ℕ) :
    (∑' n, ((Pstd).restrict (goodGrid m)) (gridHigh n)) ≠ ∞ := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (high_estimate m)
  let f := fun n : ℕ => if n < N then (1:ℝ) else 0
  let g := fun n : ℕ => (2*π+2)*peakConst m * (n:ℝ)^(-19/16:ℝ)
  have hf : Summable f := (hasSum_sum_of_ne_finset_zero (s := Finset.range N)
    (f := f) (fun i hi => if_neg (mt Finset.mem_range.mpr hi))).summable
  have hg : Summable g := (Real.summable_nat_rpow.mpr
    (by norm_num : (-19/16:ℝ) < -1)).mul_left _
  refine ne_top_of_le_ne_top (b := ∑' n, (ENNReal.ofReal (f n) + ENNReal.ofReal (g n)))
    ?_ (ENNReal.tsum_le_tsum ?_)
  · rw [ENNReal.tsum_add]
    exact ENNReal.add_ne_top.mpr ⟨hf.tsum_ofReal_ne_top,hg.tsum_ofReal_ne_top⟩
  intro n
  rcases lt_or_ge n N with h|h
  · refine le_trans ?_ (le_add_right le_rfl)
    rw [show f n = 1 from if_pos h,ENNReal.ofReal_one]
    exact (Measure.restrict_le_self _).trans prob_le_one
  exact (hN n h).trans (le_add_left le_rfl)

theorem maximum_ae : ∀ᵐ x ∂Pstd, ∀ᶠ n : ℕ in atTop, ∀ i : Fin (gridSize n),
    obs (gridRead n i) x < 2*(n:ℝ) - slack n/64 := by
  have hh (m : ℕ) : ∀ᵐ x ∂Pstd, x ∈ goodGrid m → ∀ᶠ n in atTop, x ∉ gridHigh n := by
    rw [← ae_restrict_iff' (goodGrid_meas m)]
    exact ae_eventually_notMem (high_sum m)
  filter_upwards [ae_all_iff.mpr hh,goodGrid_ae] with x hx hg
  obtain ⟨m,hm⟩ := hg
  filter_upwards [hx m hm] with n hn i
  exact lt_of_not_ge (fun h => hn ⟨i,h⟩)

def flatGrid (m : ℕ) := {x : Ω | ∀ n : ℕ, ∀ i : Fin (gridSize n),
  obs (gridRead n i) x ≤ 2*(n:ℝ)+m}

theorem flatGrid_meas (m : ℕ) : MeasurableSet (flatGrid m) := by
  simp only [flatGrid,setOf_forall]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_le (obs_meas _) measurable_const

theorem flatGrid_ae : ∀ᵐ x ∂Pstd, ∃ m, x ∈ flatGrid m := by
  filter_upwards [maximum_ae,goodGrid_ae] with x hx hg
  obtain ⟨k,hk⟩ := hg
  obtain ⟨N,hN⟩ := eventually_atTop.mp hx
  obtain ⟨m,hm⟩ := exists_nat_gt (slack N+k)
  refine ⟨m,fun n i => ?_⟩
  rcases le_total n N with h|h
  · have hs : slack n ≤ slack N := by
      unfold slack
      have hc : (n:ℝ) ≤ N := by exact_mod_cast h
      gcongr
    linarith [hk n i]
  have hs : 0 ≤ slack n := mul_nonneg (by norm_num) (log_nonneg (by simp))
  linarith [hN n h i,Nat.cast_nonneg (α := ℝ) m]

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpSoft -/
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
local instance bCountPalmSharpSoft : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpSoft : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpSoft : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpSoft : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

def softTilt (w : ℂ) (x : Ω) :=
  bias 2 w x * ENNReal.ofReal (Real.exp (-3/4*|obs w x - K w w|))

def softCost (x : Ω) (w : ℂ) := ENNReal.ofReal (Real.exp (depth w)) * softTilt w x

theorem softCost_meas : Measurable (Function.uncurry softCost) := by
  have ho : Measurable (fun p : Ω × ℂ => obs p.2 p.1) := series_meas
  have hk : Measurable (fun w => K w w) := by unfold K; fun_prop
  have hq : Measurable (fun p : Ω × ℂ => K p.2 p.2) := hk.comp measurable_snd
  exact (depth_meas.comp measurable_snd).exp.ennreal_ofReal.mul
    ((((measurable_const.mul ho).sub ((measurable_const.mul hq).div_const _)).exp.ennreal_ofReal).mul
      ((ho.sub hq).abs.const_mul (-3/4)).exp.ennreal_ofReal)

theorem softTilt_estimate (m : ℕ) (u : B) {w : ℂ} {n : ℕ}
    (hw : w ∈ shell n) (he : w = ray ‖w‖ u) :
    (∫⁻ x in goodGrid m, softTilt w x ∂Pstd) ≤
      Pstd (ballot u w n m) + ENNReal.ofReal (Real.exp (-3/4*slack n)) := by
  let E := compensated u w ⁻¹' ballotSet n m
  have hE : MeasurableSet E := compensated_meas u w (ballotSet_meas n m)
  let b := ENNReal.ofReal (Real.exp (-3/4*slack n))
  let f := fun x => E.indicator (bias 2 w) x + b * bias 2 w x
  have hf : Measurable f := ((bias_meas _ _).indicator hE).add (measurable_const.mul (bias_meas _ _))
  calc
    _ ≤ ∫⁻ x in goodGrid m, f x ∂Pstd := by
      apply setLIntegral_mono hf
      intro x hx
      by_cases ht : |obs w x - K w w| ≤ slack n
      · unfold f
        refine le_trans ?_ (le_add_right (le_refl _))
        rw [indicator_of_mem (show x ∈ E from barrier_shift u hw he hx ht)]
        exact mul_le_of_le_one_right (zero_le _) (ENNReal.ofReal_le_one.mpr
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (abs_nonneg _))))
      · unfold f
        refine le_trans ?_ (le_add_left (le_refl _))
        rw [mul_comm b]
        exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (not_le.mp ht).le (by norm_num)))) (zero_le _)
    _ ≤ ∫⁻ x, f x ∂Pstd := setLIntegral_le_lintegral _ _
    _ = _ := by
      unfold f
      rw [lintegral_add_left ((bias_meas _ _).indicator hE),lintegral_indicator hE,
        lintegral_const_mul _ (bias_meas _ _),bias_unit (mem_ball_zero_iff.mp hw.1),mul_one]
      exact congrArg (fun q => q + b) (compensated_law u hw.1 n m)


end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpArea -/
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
local instance bCountPalmSharpArea : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpArea : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpArea : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpArea : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

theorem soft_shell {G : Set Ω} {n : ℕ} {a : ℝ≥0∞}
    (h : ∀ w ∈ shell n, (∫⁻ x in G, softTilt w x ∂Pstd) ≤ a) :
    (∫⁻ x in G, ∫⁻ w in shell n, softCost x w ∂volume ∂Pstd) ≤
      ENNReal.ofReal (Real.exp 1 * Real.pi) * a := by
  rw [lintegral_lintegral_swap softCost_meas.aemeasurable]
  calc
    _ ≤ ∫⁻ _ in shell n, ENNReal.ofReal (Real.exp ((n:ℝ)+1)) * a := by
      apply setLIntegral_mono' (shell_meas n)
      intro w hw
      unfold softCost
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hw.2.2.le)) (h w hw) (zero_le _) (zero_le _)
    _ ≤ ∫⁻ _ in band n, ENNReal.ofReal (Real.exp ((n:ℝ)+1)) * a :=
      lintegral_mono_set (shell_band n)
    _ = _ := by
      rw [setLIntegral_const, band_volume,mul_right_comm,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le,← mul_assoc,← Real.exp_add,
        show (n:ℝ)+1+ -n = 1 by ring]

theorem soft_ae_on {G : Set Ω} {a : ℕ → ℝ≥0∞} (ha : (∑' n, a n) ≠ ∞)
    (h : ∀ n, ∀ w ∈ shell n, (∫⁻ x in G, softTilt w x ∂Pstd) ≤ a n) :
    ∀ᵐ x ∂(Pstd).restrict G, (∫⁻ w in D, softCost x w) ≠ ∞ := by
  have ht : (∫⁻ x in G, ∫⁻ w in D, softCost x w ∂volume ∂Pstd) ≠ ∞ := by
    rw [shell_cover]
    refine ne_top_of_le_ne_top ?_ (lintegral_mono (fun x => lintegral_iUnion_le shell (softCost x)))
    rw [lintegral_tsum (fun i => (Measurable.lintegral_prod_right
      (ν := volume.restrict (shell i)) softCost_meas).aemeasurable)]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n => soft_shell (h n))
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha
  exact (ae_lt_top (Measurable.lintegral_prod_right softCost_meas) ht).mono fun _ hx => hx.ne


theorem soft_tail : Summable (fun n : ℕ => exp (-3/4*slack n)) := by
  have h : Summable (fun k : ℕ => ((k:ℝ)+1)^(-3/2:ℝ)) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num : (-3/2:ℝ) < -1))
  apply h.congr
  intro n
  rw [slack,rpow_def_of_pos (by positivity)]
  ring_nf

theorem soft_finite : ∀ᵐ x ∂Pstd, (∫⁻ w in D, softCost x w) ≠ ∞ := by
  have ha (m : ℕ) : ∀ᵐ x ∂Pstd, x ∈ goodGrid m → (∫⁻ w in D, softCost x w) ≠ ∞ := by
    rw [← ae_restrict_iff' (goodGrid_meas m)]
    obtain ⟨a,hs,he⟩ := walk_summable m
    apply soft_ae_on (a := fun n => a n + (totalRate n + (totalRate n + totalRate n)) +
      ENNReal.ofReal (exp (-3/4*slack n)))
    · simp only [ENNReal.tsum_add,ENNReal.add_ne_top,totalRate,and_self]
      exact ⟨⟨hs,error_summable⟩,soft_tail.tsum_ofReal_ne_top⟩
    intro n w hw
    obtain ⟨u,hu⟩ := pick_ray w
    exact (softTilt_estimate m u hw hu).trans
      (add_le_add ((ballot_comparison u hw hu m).trans (add_le_add (he n u) le_rfl)) le_rfl)
  filter_upwards [ae_all_iff.mpr ha,goodGrid_ae] with x hx hg
  obtain ⟨m,hm⟩ := hg
  exact hx m hm

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpCircle -/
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
local instance bCountPalmSharpCircle : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpCircle : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpCircle : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpCircle : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


open InnerProductSpace

theorem positive_mean {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) :
    ENNReal.ofReal (∫ t, f t ∂μ) ≤ ∫⁻ t, ENNReal.ofReal (f t) ∂μ := by
  by_cases h : Integrable f μ
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part h]
    exact (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
      ENNReal.ofReal_toReal_le
  rw [integral_undef h,ENNReal.ofReal_zero]
  exact zero_le _

theorem circle_lower {f : ℂ → ℝ} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : HarmonicOnNhd f (closedBall z r)) :
    ENNReal.ofReal (2*π*f z) ≤
      ∫⁻ t in Ioo (-π) π, ENNReal.ofReal (f (z + Complex.polarCoord.symm (r,t))) := by
  refine le_trans ?_ (positive_mean (volume.restrict (Ioo (-π) π))
    (fun t => f (z + Complex.polarCoord.symm (r,t))))
  have hh : HarmonicOnNhd f (closedBall z |r|) := by rwa [abs_of_pos hr]
  have h := HarmonicOnNhd.circleAverage_eq hh
  rw [circleAverage_eq_integral_add (-π),smul_eq_mul,
    intervalIntegral.integral_comp_add_right (fun θ => f (circleMap z r θ)),
    zero_add,show 2*π + -π = π by ring,intervalIntegral.integral_of_le (by linarith [pi_pos]),
    integral_Ioc_eq_integral_Ioo] at h
  have he := congrArg (fun v => 2*π*v) h
  dsimp only at he
  rw [mul_inv_cancel_left₀ (by positivity)] at he
  simp only [Complex.polarCoord_symm_apply,Complex.ofReal_cos,Complex.ofReal_sin,← Complex.exp_mul_I]
  exact (congrArg ENNReal.ofReal he.symm).le

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpPolar -/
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
local instance bCountPalmSharpPolar : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpPolar : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpPolar : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpPolar : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


open InnerProductSpace
theorem polar_lower {f : ℂ → ℝ} {G : ℂ → ℝ≥0∞} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : HarmonicOnNhd f (closedBall z r)) (hG : Measurable G)
    (hc : ∀ w ∈ closedBall z r, ENNReal.ofReal (f w) ≤ G w) :
    ENNReal.ofReal (r/2) * ENNReal.ofReal (2*π*f z) * ENNReal.ofReal (r/2) ≤ ∫⁻ w, G w := by
  have hp : Continuous (fun p : ℝ × ℝ => z + Complex.polarCoord.symm p) := by
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  have hm : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal p.1 * G (z + Complex.polarCoord.symm p)) :=
    measurable_fst.ennreal_ofReal.mul (hG.comp hp.measurable)
  rw [← lintegral_add_left_eq_self G z,← Complex.lintegral_comp_polarCoord_symm,
    show polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-π) π from rfl,Measure.volume_eq_prod]
  simp only [smul_eq_mul]
  rw [setLIntegral_prod _ hm.aemeasurable]
  have hv : volume (Ioo (r/2) r) = ENNReal.ofReal (r/2) := by
    rw [Real.volume_Ioo,show r-r/2=r/2 by ring]
  nth_rw 2 [← hv]
  rw [← setLIntegral_const]
  refine le_trans ?_ (lintegral_mono_set (show Ioo (r/2) r ⊆ Ioi (0:ℝ) from
    fun s hs => (half_pos hr).trans hs.1))
  apply setLIntegral_mono' measurableSet_Ioo
  intro s hs
  have hs' := (half_pos hr).trans hs.1
  have h := circle_lower hs' (show HarmonicOnNhd f (closedBall z s) from
    fun w hw => hf w (closedBall_subset_closedBall hs.2.le hw))
  dsimp only
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul (ENNReal.ofReal_le_ofReal hs.1.le) (h.trans (lintegral_mono ?_))
    (zero_le _) (zero_le _)
  intro t
  apply hc
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,Complex.norm_polarCoord_symm,
    abs_of_pos hs']
  exact hs.2.le

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpNeighborhood -/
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
local instance bCountPalmSharpNeighborhood : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpNeighborhood : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpNeighborhood : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpNeighborhood : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


def innerRadius (z : ℂ) := exp (-depth z)/4

theorem inner_near {z w : ℂ} (hz : z ∈ D) (hw : w ∈ closedBall z (innerRadius z)) :
    w ∈ D ∧ |depth z - depth w| ≤ 1 := by
  have hu := mem_ball_zero_iff.mp hz
  rw [mem_closedBall,innerRadius,exp_depth hz] at hw
  have ha := abs_norm_sub_norm_le w z
  rw [dist_eq_norm] at hw
  obtain ⟨hl,hr⟩ := abs_le.mp (ha.trans hw)
  have hv : w ∈ D := mem_ball_zero_iff.mpr (by nlinarith [sq_nonneg (1-‖z‖)])
  have hv' := mem_ball_zero_iff.mp hv
  have he := abs_le.mpr (show -((1-‖z‖^2)/4) ≤ ‖w‖-‖z‖ ∧ ‖w‖-‖z‖ ≤ (1-‖z‖^2)/4 from ⟨hl,hr⟩)
  have hm := mul_le_mul he (by linarith : ‖w‖+‖z‖ ≤ 2) (by positivity) (by linarith [depth_pos_arg hz])
  rw [← abs_of_nonneg (by positivity : 0 ≤ ‖w‖+‖z‖),← abs_mul,abs_le] at hm
  have hp := depth_pos_arg hz
  have hq := depth_pos_arg hv
  have he' : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  refine ⟨hv,abs_le.mpr ⟨?_,?_⟩⟩
  · suffices depth w ≤ 1+depth z by linarith
    rw [← exp_le_exp,exp_add]
    simp only [depth,exp_neg,exp_log hp,exp_log hq]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right he' hq.le]
  · rw [sub_le_iff_le_add,← exp_le_exp,exp_add]
    simp only [depth,exp_neg,exp_log hp,exp_log hq]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right he' hp.le]

end MarkLimit
end DiskDet.TripleAction.Palm

end
end
