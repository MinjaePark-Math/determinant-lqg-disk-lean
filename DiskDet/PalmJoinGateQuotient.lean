import DiskDet.PalmJoinDom

/-! ## PalmJoinDominated -/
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
local instance bCountPalmJoinDominated : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinDominated : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinDominated : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinDominated : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def wingSeq (n : ℕ) (w z : B) (a : ℕ → ℝ) (L : ℝ) (u : Ω) (p : ℕ × ℕ) :=
  wing n w z (a p.1) (a p.2) L u

def wingConverges (n : ℕ) (w z : B) (a : ℕ → ℝ) (L : ℝ) :=
  ∀ᵐ u ∂Pstd, ∃ t : ℝ≥0∞, t ≠ ∞ ∧ Tendsto (wingSeq n w z a L u) atTop (𝓝 t)

theorem wing_cauchy (n : ℕ) (w z : B) {C : ℝ≥0∞} (hc : C ≠ ∞)
    (h : envelopeAt (joined n w z) w z C) {a : ℕ → ℝ}
    (hb : ∀ i, a i < 2) (ht : Tendsto a atTop (𝓝 2)) (L : ℝ)
    (hw : wingConverges n w z a L) (hz : wingConverges n z w a L) :
    CauchySeq (orthSeq (joined n w z) w z a L) := by
  let F := fun (q : ℕ × ℕ) u => wingSeq n w z a L u q * wingSeq n z w a L u q.swap
  let H := fun u => limUnder atTop (fun q => F q u)
  have hf : ∀ᵐ u ∂Pstd, Tendsto (fun q => F q u) atTop (𝓝 (H u)) := by
    have hs : Tendsto Prod.swap (atTop : Filter (ℕ × ℕ)) atTop := by
      rw [← prod_atTop_atTop_eq]
      exact tendsto_snd.prodMk tendsto_fst
    filter_upwards [hw,hz] with u hu hv
    obtain ⟨t,he,ht'⟩ := hu
    obtain ⟨r,hr,hr'⟩ := hv
    have hp : Tendsto (fun q => F q u) atTop (𝓝 (t*r)) :=
      ENNReal.Tendsto.mul ht' (Or.inr hr) (hr'.comp hs) (Or.inr he)
    unfold H
    rw [hp.limUnder_eq]
    exact hp
  obtain ⟨G,hG,hg⟩ := wing_majorant n w z hc h L
  have hm : ∀ᶠ q in atTop, ∀ᵐ u ∂Pstd, F q u ≤ G u :=
    (charges_eventually hb ht).mono fun _ hq => ae_of_all _ (hg hq)
  have hH : (∫⁻ u, H u ∂Pstd) ≠ ∞ := by
    refine ne_top_of_le_ne_top hG (lintegral_mono_ae ?_)
    filter_upwards [hf] with u hu
    exact le_of_tendsto hu ((charges_eventually hb ht).mono fun _ hq => hg hq u)
  have hF (q : ℕ × ℕ) : Measurable (F q) :=
    (wing_meas n w z (a q.1) (a q.2) L).mul (wing_meas n z w (a q.2) (a q.1) L)
  have hl := tendsto_lintegral_filter_of_dominated_convergence G
    (Eventually.of_forall hF) hm hG hf
  refine Tendsto.cauchySeq (x := (∫⁻ u, H u ∂Pstd).toReal) ?_
  exact ((ENNReal.tendsto_toReal hH).comp hl).congr'
    (Eventually.of_forall fun q => by unfold orthSeq; rw [wing_product]; rfl)
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinWingLimit -/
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
local instance bCountPalmJoinWingLimit : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinWingLimit : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinWingLimit : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinWingLimit : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem finite_of_wings {w z : B} (hne : w ≠ z) {a : ℕ → ℝ} (hb : ∀ i, a i < 2)
    (ht : Tendsto a atTop (𝓝 2)) {L : ℝ}
    (h : ∀ᶠ n in atTop, wingConverges n w z a L ∧ wingConverges n z w a L) :
    finiteOff w z a L := by
  obtain ⟨C,hc,_,hh⟩ := common_ceiling hne
  filter_upwards [joined_order hne zero_lt_one,h] with n hn hw
  exact wing_cauchy n w z hc (hh _ hn.1) hb ht L hw.1 hw.2

def twoWings (m : ℕ) (a : ℕ → ℝ) :=
  ∀ᵐ p ∂mCircle.prod mCircle, p.1 ≠ p.2 →
    ∀ᶠ n in atTop, wingConverges n p.1 p.2 a m ∧ wingConverges n p.2 p.1 a m

theorem off_of_wings (m : ℕ) {a : ℕ → ℝ} (hb : ∀ i, a i < 2)
    (ht : Tendsto a atTop (𝓝 2)) (h : twoWings m a) : offLimit m a := by
  apply off_of_finite m hb ht
  filter_upwards [h] with p hp hn
  exact finite_of_wings hn hb ht (hp hn)

open PerimeterDraw ModeChange CriticalLocalization NearCritical
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open SubcriticalRadial ModeChange.Subcritical Sobolev.Change
variable {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i < 2)

theorem length_of_wings (ht : Tendsto a atTop (𝓝 2))
    (ho : ∀ m, twoWings m a) :
    ∃ V : Ω → Perimeter, Measurable V ∧
      CriticalLength.InProbability Pstd (fun i => nearLength (ha i) (hb i)) V ∧
      (∀ᵐ x ∂Pstd, finite (V x) ≠ 0 ∧ NoAtoms (finite (V x)).toMeasure) := by
  exact joined_length ha hb ht fun m => off_of_wings m hb ht (ho m)
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinRadial -/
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
local instance bCountPalmJoinRadial : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinRadial : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinRadial : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinRadial : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem radial_step (w : B) (i j n : ℕ) :
    partialK (n+1) (pt i w) (pt j w) =
      partialK n (pt i w) (pt j w) +
        2 * ((radiusAt i * radiusAt j)^(n+1) * ((n:ℝ)+1)⁻¹) := by
  have he : pt i w * conj (pt j w) = ↑(radiusAt i * radiusAt j) := by
    rw [pt,pt,map_mul,Complex.conj_ofReal,mul_mul_mul_comm,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,w.property,one_pow,Complex.ofReal_one,mul_one,Complex.ofReal_mul]
  rw [partial_eq,partial_eq,he,abelPartial,Finset.sum_range_succ,Complex.add_re,mul_add]
  simp only [abelPartial,abelTerm,← Complex.ofReal_pow,← Complex.ofReal_inv,
    ← Complex.ofReal_mul,Complex.ofReal_re]

theorem radial_mono (w : B) (i j : ℕ) :
    Monotone (fun n => partialK n (pt i w) (pt j w)) := by
  apply monotone_nat_of_le_succ
  intro n
  dsimp
  rw [radial_step]
  have hi := r_nonneg i
  have := r_nonneg j
  exact le_add_of_nonneg_right (by positivity)

theorem radial_sandwich (w : B) (i j n : ℕ) :
    0 ≤ partialK n (pt i w) (pt j w) ∧
    partialK n (pt i w) (pt j w) ≤ K (pt i w) (pt j w) := by
  have h := radial_mono w i j
  refine ⟨le_trans (by simp [partialK]) (h (Nat.zero_le n)),?_⟩
  have he : Tendsto (fun m : ℕ => 2*m) atTop atTop :=
    tendsto_atTop_mono (fun m => by dsimp; omega) tendsto_id
  have ht : Tendsto (fun m => partialK m (pt i w) (pt j w)) atTop
      (𝓝 (K (pt i w) (pt j w))) :=
    (mode_covariance (pt_lt i w) (pt_lt j w)).tendsto_sum_nat.comp he
  exact ge_of_tendsto ht ((eventually_ge_atTop n).mono fun _ hk => h hk)

def highCov (n : ℕ) (w : B) (i j : ℕ) :=
  K (pt i w) (pt j w) - partialK n (pt i w) (pt j w)

def response (n : ℕ) := 2 * ((radiusAt 1 * radiusAt 1)^(n+1) * ((n:ℝ)+1)⁻¹)

theorem response_pos (n : ℕ) : 0 < response n := by
  have := r_pos (by decide : 0 < 1)
  unfold response
  positivity

theorem high_response (n : ℕ) (w : B) (i : ℕ) :
    response n ≤ highCov n w (i+1) 1 ∧ highCov n w (i+1) 1 ≤ 6 := by
  have h := (radial_sandwich w (i+1) 1 (n+1)).2
  rw [radial_step] at h
  unfold highCov
  constructor
  · have := r_nonneg 1
    apply le_sub_iff_add_le'.mpr
    refine le_trans ?_ h
    unfold response
    have hr := r_mono (show 1 ≤ i+1 by omega)
    gcongr
  have he := K_le_time (i+1) 1 w w
  norm_num at he
  linarith [(radial_sandwich w (i+1) 1 n).1]
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinHigh -/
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
local instance bCountPalmJoinHigh : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinHigh : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinHigh : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinHigh : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def highRay (n : ℕ) (w : B) : Ensemble Pstd Twig :=
  fromForms (fun i => highForm n _ (pt_lt (i.1+1) w))
    (fun i j => highCov n w (i.1+1) (j.1+1))
    (fun _ _ => high_pairs n (pt_lt _ _) (pt_lt _ _))

def lowRay (n : ℕ) (w : B) : Ensemble Pstd Twig :=
  fromForms (fun i => lowForm n (pt (i.1+1) w))
    (fun i j => partialK n (pt (i.1+1) w) (pt (j.1+1) w))
    (fun _ _ => low_pairs n _ _)

theorem high_low (n : ℕ) (w : B) (b : Twig → ℝ) (L : ℝ) :
    orthProb ((lowRay n w).add (highRay n w)) b L = orthProb (pairRay w w) b L := by
  have h (i j : Twig) : ((lowRay n w).add (highRay n w)).cov i j = (pairRay w w).cov i j := by
    simp [lowRay,highRay,highCov,fromForms,Ensemble.add,pairRay,samples]
  unfold orthProb
  exact le_antisymm
    (orthant_order _ _ (fun i j => (h i j).le) (fun i => (h i i).symm) _)
    (orthant_order _ _ (fun i j => (h i j).ge) (fun i => h i i) _)

def highPath (n : ℕ) (w : B) (x : Ω) (i : ℕ) :=
  (highForm n _ (pt_lt (i+1) w)).val x

def highSafe (n : ℕ) (w : B) (b : ℕ → ℝ) (d h : ℝ) :=
  {x | ∀ i, highPath n w x i ≤ b i + d*↑(i+1) + h}

theorem high_eq (n : ℕ) (w : B) (b : ℕ → ℝ) (d h : ℝ) :
    Pstd (highSafe n w b d h) =
      orthProb (highRay n w) (fun i => b i.1 + d*↑(i.1+1)) h := by
  exact congrArg Pstd (Set.ext fun _ =>
    ⟨fun hx i => hx i.1,fun hx i => hx (i,false)⟩)

theorem high_step (n : ℕ) (w : B) (b : ℕ → ℝ) (d h : ℝ)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    Pstd (highSafe n w b d (h + t*response n)) ≤ Pstd (highSafe n w b d h) +
      ENNReal.ofReal (t*exp 12) * Pstd (highSafe n w b d (h+12)) := by
  rw [high_eq,high_eq,high_eq]
  have hv : pairVar (highRay n w) (0,false) (0,true) = 4 * highCov n w 1 1 := by
    simp [pairVar,highRay,fromForms]
    ring
  have hl := high_response n w 0
  have hp := response_pos n
  refine (orth_step (highRay n w) (0,false) (0,true) _ (response n) 12
    (by rw [hv];linarith) ?_ ?_ ht hu h).trans ?_
  · intro k
    change response n ≤ highCov n w (k.1+1) 1 + highCov n w (k.1+1) 1
    linarith [(high_response n w k.1).1]
  · intro k
    change highCov n w (k.1+1) 1 + highCov n w (k.1+1) 1 ≤ 12
    linarith [(high_response n w k.1).2]
  · apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_right _ (zero_le _)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by rw [hv];linarith)) ht)

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinHighBound -/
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
local instance bCountPalmJoinHighBound : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinHighBound : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinHighBound : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinHighBound : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem high_compare (n : ℕ) (w : B) {b : ℕ → ℝ} {M : ℝ} (hb : ∀ i, b i ≤ M)
    (d h : ℝ) (q : ℕ) :
    Pstd {x | budget n x ≤ (q:ℝ)} * Pstd (highSafe n w b d h) ≤
      Pstd (pathAt w ⁻¹' down (line (max 0 (M+h+q)) d)) := by
  let f : Twig → ℝ := fun i => d*↑(i.1+1)
  let H := max 0 (M+h+q)
  refine le_trans (b := orthProb ((lowRay n w).add (highRay n w)) f H) ?_ ?_
  · rw [← Measure.prod_prod]
    apply measure_mono
    intro p hp i
    have hx : budget n p.1 ≤ q := hp.1
    have hy := hp.2 i.1
    change (lowForm n (pt (i.1+1) w)).val p.1 + highPath n w p.2 i.1 ≤
      d * ↑(i.1+1) + max 0 (M+h+q)
    linarith [(abs_le.mp (low_budget n (pt_lt (i.1+1) w) p.1)).2,hb i.1,le_max_right (0:ℝ) (M+h+q)]
  rw [high_low]
  apply measure_mono_ae
  filter_upwards [regular_ae] with x hx
  intro he i
  cases i with
  | zero =>
    have hf : pt 0 w = 0 := by simp [pt,radiusAt]
    simp [pathAt,hf,obs_eq hx (by simp : ‖(0:ℂ)‖ < 1),field_zero,line]
  | succ i =>
    change pathAt w x (i+1) ≤ H + d*↑(i+1)
    rw [add_comm H]
    exact he (i,false)

def highRatio (n : ℕ) (w : B) (b : ℕ → ℝ) (h d : ℝ) :=
  (Pstd (highSafe n w b d h)).toReal / d

theorem high_bound (n : ℕ) (w : B) {b : ℕ → ℝ} {M : ℝ} (hb : ∀ i, b i ≤ M) (h : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℝ}, 0 < d → d ≤ 1/64 → highRatio n w b h d ≤ C := by
  obtain ⟨q,hq⟩ := budget_band n
  let A := Pstd {x | budget n x ≤ (q:ℝ)}
  have hp : 0 < A.toReal := ENNReal.toReal_pos hq (measure_ne_top _ _)
  obtain ⟨c,hc,hl⟩ := ray_linear
  refine ⟨c * exp (4*max 0 (M+h+q)) / A.toReal,by positivity,?_⟩
  intro d hd he
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((high_compare n w hb d h q).trans (hl w (le_max_left _ _) hd he))
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at hh
  rw [highRatio,div_le_div_iff₀ hd hp]
  unfold A
  linarith
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinLipschitz -/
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
local instance bCountPalmJoinLipschitz : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinLipschitz : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinLipschitz : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinLipschitz : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem high_mono (n : ℕ) (w : B) (b : ℕ → ℝ) {d : ℝ} (hd : 0 < d) :
    Monotone (fun h => highRatio n w b h d) := by
  intro r s h
  refine div_le_div_of_nonneg_right (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono ?_)) hd.le
  intro x hx i
  exact (hx i).trans (add_le_add le_rfl h)

theorem high_raise (n : ℕ) (w : B) (b : ℕ → ℝ) {d t : ℝ} (hd : 0 < d)
    (ht : 0 ≤ t) (hu : t ≤ 1) (r : ℝ) :
    highRatio n w b (r+t*response n) d ≤ highRatio n w b r d +
      t*exp 12 * highRatio n w b (r+12) d := by
  have h := ENNReal.toReal_mono (by finiteness) (high_step n w b d r ht hu)
  rw [ENNReal.toReal_add (measure_ne_top _ _) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at h
  unfold highRatio
  rw [← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right h hd.le

theorem high_lip (n : ℕ) (w : B) {b : ℕ → ℝ} {M : ℝ} (hb : ∀ i, b i ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d r s : ℝ}, 0 < d → d ≤ 1/64 → r ≤ 0 → r ≤ s →
      s-r ≤ response n → highRatio n w b s d ≤ highRatio n w b r d + C * (s-r) := by
  obtain ⟨D,hD,h⟩ := high_bound n w hb 12
  have hn := response_pos n
  refine ⟨exp 12 * D / response n,by positivity,?_⟩
  intro d r s hd hu hr hs he
  have hh := high_raise n w b hd (div_nonneg (sub_nonneg.mpr hs) hn.le)
    ((div_le_one hn).mpr he) r
  rw [div_mul_cancel₀ _ hn.ne',show r+(s-r) = s by ring] at hh
  refine hh.trans (add_le_add le_rfl ?_)
  have hu' := (high_mono n w b hd (show r+12 ≤ 12 by linarith)).trans (h hd hu)
  exact (mul_le_mul_of_nonneg_left hu' (mul_nonneg (div_nonneg (sub_nonneg.mpr hs) hn.le)
    (exp_pos _).le)).trans (le_of_eq (by ring))

def wingWall (n : ℕ) (w z : B) (L : ℝ) (u : Ω) (i : ℕ) :=
  pairWall w z 2 2 (i,false) + L - (lowForm n (pt (i+1) w)).val u

def crossMax (w z : B) := 2 + |-2 * log (‖z.val-w.val‖/2)|

theorem cross_abs {w z : B} (hne : w ≠ z) (i : ℕ) :
    |K (pt i w) (ray 1 z)| ≤ crossMax w z := by
  have h := ray_sep zero_le_one i w z hne.symm
  unfold crossMax
  exact abs_le.mpr ⟨by linarith [cross_floor w z i,abs_nonneg (-2*log (‖z.val-w.val‖/2))],
    by linarith [le_abs_self (-2*log (‖z.val-w.val‖/2))]⟩

theorem wing_bounded (n : ℕ) {w z : B} (hne : w ≠ z) (L : ℝ) (u : Ω) (i : ℕ) :
    |wingWall n w z L u i| ≤ |L| + 4 + crossMax w z + budget n u := by
  have he := abs_le.mp (cross_abs hne (i+1))
  have ha := abs_le.mp (low_budget n (pt_lt (i+1) w) u)
  have hh := ray_time (r := 1) ⟨zero_le_one,le_rfl⟩ (i+1) w w
  simp only [wingWall,pairWall,Bool.false_eq_true,↓reduceIte]
  exact abs_le.mpr ⟨by linarith [neg_le_abs L], by linarith [root_lower (i+1) w,le_abs_self L]⟩

def wingError (w z : B) (a b : ℝ) := 2*(2-a) + (2-b)/2*crossMax w z

theorem wing_error {w z : B} (hne : w ≠ z) {a b : ℝ} (ha : a < 2) (hb : b < 2)
    (i : ℕ) :
    |pairWall w z a b (i,false) - (pairWall w z 2 2 (i,false) + (2-a)*↑(i+1))| ≤
      wingError w z a b := by
  have hl := abs_le.mp (cross_abs hne (i+1))
  have hc := mul_le_mul_of_nonneg_left hl.1 (by linarith : 0 ≤ (2-b)/2)
  have hd := mul_le_mul_of_nonneg_left hl.2 (by linarith : 0 ≤ (2-b)/2)
  have hu := mul_le_mul_of_nonneg_left (ray_time (r := 1) ⟨zero_le_one,le_rfl⟩ (i+1) w w)
    (by linarith : 0 ≤ 2-a)
  have hv := mul_le_mul_of_nonneg_left (root_lower (i+1) w) (by linarith : 0 ≤ 2-a)
  simp only [pairWall,Bool.false_eq_true,↓reduceIte,wingError]
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinStability -/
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
local instance bCountPalmJoinStability : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinStability : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinStability : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinStability : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem wing_trap (n : ℕ) {w z : B} (hne : w ≠ z) {a b : ℝ} (ha : a < 2) (hb : b < 2)
    (L : ℝ) (u : Ω) :
    highSafe n w (wingWall n w z L u) (2-a) (-wingError w z a b) ⊆ wingSet n w z a b L u ∧
    wingSet n w z a b L u ⊆ highSafe n w (wingWall n w z L u) (2-a) (wingError w z a b) := by
  constructor
  · intro x hx i
    have h := hx i
    unfold wingWall highPath at h
    unfold wingPath
    linarith [(abs_le.mp (wing_error hne ha hb i)).1]
  intro x hx i
  have h := hx i
  unfold wingPath at h
  unfold wingWall highPath
  linarith [(abs_le.mp (wing_error hne ha hb i)).2]

theorem wing_real (n : ℕ) (w z : B) {a : ℝ} (ha : a < 2) (b L : ℝ) (u : Ω) :
    2 * (wing n w z a b L u).toReal = (Pstd (wingSet n w z a b L u)).toReal / (2-a) := by
  rw [wing,ENNReal.toReal_mul,show (criticalScale a : ℝ≥0∞) = ENNReal.ofReal (1/(2*(2-a))) by rfl,
    ENNReal.toReal_ofReal (by have := sub_pos.mpr ha; positivity)]
  have := (sub_pos.mpr ha).ne'
  field_simp

theorem wing_stability (n : ℕ) {w z : B} (hne : w ≠ z) (L : ℝ) (u : Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ}, a < 2 → b < 2 → 2-a ≤ 1/64 →
      wingError w z a b ≤ response n →
      |2 * (wing n w z a b L u).toReal - highRatio n w (wingWall n w z L u) 0 (2-a)| ≤
        C * wingError w z a b := by
  obtain ⟨C,hc,h⟩ := high_lip n w (fun i =>
    (le_abs_self _).trans (wing_bounded n hne L u i))
  refine ⟨C,hc,?_⟩
  intro a b ha hb hd he
  have hp : 0 ≤ wingError w z a b := by
    have h₁ := sub_pos.mpr ha
    have := sub_pos.mpr hb
    unfold wingError crossMax
    positivity
  have h₁ := h (sub_pos.mpr ha) hd le_rfl hp (by simpa using he)
  have h₂ := h (sub_pos.mpr ha) hd (neg_nonpos.mpr hp) (neg_nonpos.mpr hp) (by simpa using he)
  simp only [sub_zero,zero_sub,neg_neg] at h₁ h₂
  obtain ⟨hl,hu⟩ := wing_trap n hne ha hb L u
  have h₃ := div_le_div_of_nonneg_right
    (ENNReal.toReal_mono (measure_ne_top Pstd _) (measure_mono hl)) (sub_pos.mpr ha).le
  have h₄ := div_le_div_of_nonneg_right
    (ENNReal.toReal_mono (measure_ne_top Pstd _) (measure_mono hu)) (sub_pos.mpr ha).le
  rw [wing_real _ _ _ ha]
  unfold highRatio at *
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def tailLimit (n : ℕ) (w : B) (b : ℕ → ℝ) :=
  ∃ t : ℝ, Tendsto (highRatio n w b 0) (𝓝[>] 0) (𝓝 t)

theorem wing_of_tail (n : ℕ) {w z : B} (hne : w ≠ z) {a : ℕ → ℝ} (hb : ∀ i, a i < 2)
    (ht : Tendsto a atTop (𝓝 2)) (L : ℝ)
    (h : ∀ᵐ u ∂Pstd, tailLimit n w (wingWall n w z L u)) : wingConverges n w z a L := by
  have h₁ : Tendsto (fun q : ℕ × ℕ => a q.1) atTop (𝓝 2) := by
    rw [← prod_atTop_atTop_eq]
    exact ht.comp tendsto_fst
  have h₂ : Tendsto (fun q : ℕ × ℕ => a q.2) atTop (𝓝 2) := by
    rw [← prod_atTop_atTop_eq]
    exact ht.comp tendsto_snd
  have he : Tendsto (fun q : ℕ × ℕ => wingError w z (a q.1) (a q.2)) atTop (𝓝 0) := by
    simpa only [wingError,sub_self,mul_zero,zero_div,zero_mul,add_zero] using
      (((h₁.const_sub 2).const_mul 2).add (((h₂.const_sub 2).div_const 2).mul_const (crossMax w z)))
  have hd : Tendsto (fun q : ℕ × ℕ => 2-a q.1) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [sub_self] using h₁.const_sub 2,
      Eventually.of_forall fun _ => sub_pos.mpr (hb _)⟩
  filter_upwards [h] with u hu
  obtain ⟨t,ht'⟩ := hu
  obtain ⟨C,_,hc⟩ := wing_stability n hne L u
  let F := fun q : ℕ × ℕ => 2 * (wingSeq n w z a L u q).toReal
  let G := fun q : ℕ × ℕ => highRatio n w (wingWall n w z L u) 0 (2-a q.1)
  have hh : Tendsto (fun q => F q - G q) atTop (𝓝 0) := by
    have hz := he.const_mul C
    rw [mul_zero] at hz
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [charges_eventually hb ht,he.eventually (ge_mem_nhds (response_pos n))] with q hq hk
    rw [Real.norm_eq_abs]
    exact hc (hb _) (hb _) hq.2.2.1 hk
  have hm : Tendsto F atTop (𝓝 t) := by
    have hg : Tendsto G atTop (𝓝 t) := ht'.comp hd
    simpa only [sub_add_cancel,zero_add] using hh.add hg
  refine ⟨ENNReal.ofReal (t/2),ENNReal.ofReal_ne_top,?_⟩
  refine (ENNReal.tendsto_ofReal (hm.div_const 2)).congr' (Eventually.of_forall ?_)
  intro q
  dsimp only [F]
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact ENNReal.ofReal_toReal (by unfold wingSeq wing; finiteness)
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinSoft -/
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
local instance bCountPalmJoinSoft : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinSoft : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinSoft : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinSoft : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def gatePath (b : ℕ → ℝ) (e d : ℝ) (y : Ω) (i : ℕ) :=
  fence 0 i + (y i - b i + d*↑(i+1))/e

def gateMass (n : ℕ) (w : B) (b : ℕ → ℝ) (e d : ℝ) :=
  ∫⁻ x, permanent 0 (gatePath b e d (highPath n w x)) ∂Pstd

theorem highSafe_meas (n : ℕ) (w : B) (b : ℕ → ℝ) (d h : ℝ) :
    MeasurableSet (highSafe n w b d h) := by
  simp only [highSafe,setOf_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le
    (highForm n _ (pt_lt (i+1) w)).meas measurable_const

theorem gate_sandwich (n : ℕ) (w : B) (b : ℕ → ℝ) {e : ℝ} (he : 0 < e) (d : ℝ) :
    Pstd (highSafe n w b d 0) ≤ gateMass n w b e (-d) ∧
    gateMass n w b e (-d) ≤ Pstd (highSafe n w b d e) := by
  unfold gateMass
  constructor
  · rw [← lintegral_indicator_one (highSafe_meas _ _ _ _ _)]
    apply lintegral_mono
    intro x
    dsimp only
    by_cases hx : x ∈ highSafe n w b d 0
    · rw [indicator_of_mem hx,Pi.one_apply,permanent_at (N := 0) ?_,alive,ENNReal.ofReal_one]
      intro i _
      unfold gatePath
      exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (by linarith [hx i]) he.le)
    rw [indicator_of_notMem hx]
    exact zero_le _
  rw [← lintegral_indicator_one (highSafe_meas _ _ _ _ _)]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ highSafe n w b d e
  · rw [indicator_of_mem hx]
    exact permanent_le _ _
  rw [indicator_of_notMem hx]
  by_contra! hp
  apply hx
  intro i
  have ha : 0 < alive 0 (gatePath b e (-d) (highPath n w x)) (i+1) :=
    ENNReal.ofReal_pos.mp (hp.trans_le (iInf_le _ (i+1)))
  have hh := alive_below ha (Nat.lt_succ_self i)
  unfold gatePath at hh
  have hd := (div_lt_iff₀ he).mp (lt_of_add_lt_add_left hh)
  linarith

def gateLimit (n : ℕ) (w : B) (b : ℕ → ℝ) :=
  ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ t : ℝ,
    Tendsto (fun d => (gateMass n w b e (-d)).toReal/d) (𝓝[>] (0:ℝ)) (𝓝 t)

theorem tail_of_gate (n : ℕ) (w : B) {b : ℕ → ℝ} {M : ℝ} (hb : ∀ i, b i ≤ M)
    (hg : gateLimit n w b) : tailLimit n w b := by
  obtain ⟨C,_,h⟩ := high_lip n w hb
  let F := highRatio n w b 0
  suffices h : Cauchy (Filter.map F (𝓝[>] (0:ℝ))) from CompleteSpace.complete h
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro δ hd
  have hc : Tendsto (fun e : ℝ => C*e) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (show Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0)
      from nhdsWithin_le_nhds).const_mul C
  have hev : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e ∧ e ≤ response n ∧ C*e < δ/4 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_le_nhds (response_pos n)).filter_mono nhdsWithin_le_nhds,
      hc.eventually (gt_mem_nhds (by positivity : (0:ℝ) < δ/4))] with e he hu hv
    exact ⟨he,hu,hv⟩
  obtain ⟨e,⟨he,hu,hv⟩,t,ht⟩ := (hev.and hg).exists
  refine ⟨ball t (δ/2),?_,?_⟩
  · rw [Filter.mem_map]
    filter_upwards [self_mem_nhdsWithin,
      (eventually_le_nhds (by norm_num : (0:ℝ) < 1/64)).filter_mono nhdsWithin_le_nhds,
      ht.eventually (ball_mem_nhds t (by positivity : 0 < δ/4))] with d hp hk hi
    have hd' : 0 < d := hp
    obtain ⟨hl,hr⟩ := gate_sandwich n w b he d
    have hu' := div_le_div_of_nonneg_right (ENNReal.toReal_mono (measure_ne_top _ _) hr) hd'.le
    have hl' := div_le_div_of_nonneg_right (ENNReal.toReal_mono
      (ne_top_of_le_ne_top (measure_ne_top _ _) hr) hl) hd'.le
    have hg' := h hd' hk le_rfl he.le (by simpa using hu)
    rw [sub_zero] at hg'
    have hi' := mem_ball.mp hi
    rw [Real.dist_eq,abs_lt] at hi'
    change dist (highRatio n w b 0 d) t < δ/2
    rw [Real.dist_eq,abs_lt]
    unfold highRatio at *
    constructor <;> linarith
  intro x hx y hy
  exact (dist_triangle x t y).trans_lt (by rw [dist_comm t y]; linarith [mem_ball.mp hx,mem_ball.mp hy])
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinGateSlope -/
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
local instance bCountPalmJoinGateSlope : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinGateSlope : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinGateSlope : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinGateSlope : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem linear_gate (b : ℕ → ℝ) (e : ℝ) (k : ℕ) (y : Ω) (c : ℝ) :
    linearNear (fun d => alive 0 (gatePath b e (c*d) y) k) := by
  have h (a : ℝ) : linearNear (fun _ => a) := ⟨0,by simp⟩
  induction k with
  | zero => exact h 1
  | succ k ih =>
    refine ih.min ((h 0).max ?_)
    refine ⟨-c*↑(k+1)/e,Eventually.of_forall fun d => ?_⟩
    dsimp only [gatePath]
    ring

def gateSlope (b : ℕ → ℝ) (e : ℝ) (k : ℕ) (y : Ω) (d : ℝ) :=
  (alive 0 (gatePath b e (-d) y) k - alive 0 (gatePath b e d y) k)/d

theorem gateSlope_limit (b : ℕ → ℝ) (e : ℝ) (k : ℕ) (y : Ω) :
    ∃ v : ℝ, Tendsto (gateSlope b e k y) (𝓝[>] 0) (𝓝 v) := by
  obtain ⟨a,ha⟩ := linear_gate b e k y (-1)
  obtain ⟨c,hc⟩ := linear_gate b e k y 1
  simp only [neg_one_mul,neg_zero,one_mul] at ha hc
  refine ⟨a-c,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [ha,hc,self_mem_nhdsWithin] with d h₁ h₂ h₃
  have hd : 0 < d := h₃
  rw [gateSlope,h₁,h₂,eq_div_iff hd.ne']
  ring

theorem gateSlope_bound (b : ℕ → ℝ) {e : ℝ} (he : 0 < e) (k : ℕ) (y : Ω)
    {d : ℝ} (hd : 0 < d) : ‖gateSlope b e k y d‖ ≤ 2*k/e := by
  rw [Real.norm_eq_abs,gateSlope,abs_div,abs_of_pos hd,div_le_iff₀ hd,abs_le]
  constructor
  · have hh : alive 0 (gatePath b e d y) k ≤ alive 0 (gatePath b e (-d) y) k := by
      apply alive_order
      intro i _
      unfold gatePath
      exact add_le_add le_rfl (div_le_div_of_nonneg_right (by
        nlinarith [Nat.cast_nonneg (α := ℝ) (i+1)]) he.le)
    have hp : 0 ≤ 2*(k:ℝ)/e*d := by positivity
    linarith
  rw [sub_le_iff_le_add']
  apply alive_compare (by positivity)
  intro i hi
  unfold gatePath
  have hk : (↑(i+1) : ℝ) ≤ k := by exact_mod_cast hi
  have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk
    (by positivity : 0 ≤ 2*d)) he.le
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinGateMass -/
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
local instance bCountPalmJoinGateMass : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinGateMass : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinGateMass : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinGateMass : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def gateResidue (n : ℕ) (w : B) (b : ℕ → ℝ) (e d : ℝ) (k : ℕ) :=
  ∫⁻ x, ENNReal.ofReal (alive 0 (gatePath b e d (highPath n w x)) k) ∂Pstd

theorem gate_read (n : ℕ) (w : B) (b : ℕ → ℝ) (e d : ℝ) (k : ℕ) :
    Measurable (fun x => alive 0 (gatePath b e d (highPath n w x)) k) :=
  (alive_meas 0 k).comp (measurable_pi_lambda _ fun i => measurable_const.add
    ((((highForm n _ (pt_lt (i+1) w)).meas.sub_const _).add_const _).div_const _))

theorem gate_int (n : ℕ) (w : B) (b : ℕ → ℝ) (e d : ℝ) (k : ℕ) :
    Integrable (fun x => alive 0 (gatePath b e d (highPath n w x)) k) Pstd := by
  refine (integrable_const (1:ℝ)).mono' (gate_read n w b e d k).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (alive_pos _ _ _)]
  exact alive_le _ _ _

theorem gateResidue_limit (n : ℕ) (w : B) (b : ℕ → ℝ) (e d : ℝ) :
    Tendsto (gateResidue n w b e d) atTop (𝓝 (gateMass n w b e d)) := by
  apply tendsto_lintegral_of_dominated_convergence (fun _ => 1)
    (fun k => (gate_read n w b e d k).ennreal_ofReal)
    (fun k => ae_of_all _ fun x => ENNReal.ofReal_le_one.mpr (alive_le _ _ _)) (by simp)
  filter_upwards with x
  exact tendsto_atTop_iInf (show Antitone (fun k =>
    ENNReal.ofReal (alive 0 (gatePath b e d (highPath n w x)) k)) from
      fun i j h => ENNReal.ofReal_le_ofReal (alive_anti _ _ h))

theorem gate_finite (n : ℕ) (w : B) (b : ℕ → ℝ) (e d : ℝ) :
    gateMass n w b e d ≠ ∞ :=
  ne_top_of_le_ne_top (show (∫⁻ _ : Ω, (1:ℝ≥0∞) ∂Pstd) ≠ ∞ by simp)
    (lintegral_mono fun _ => permanent_le _ _)

theorem gate_zero (n : ℕ) (w : B) {b : ℕ → ℝ} {M : ℝ} (hb : ∀ i, b i ≤ M)
    {e d : ℝ} (he : 0 < e) (hd : 0 ≤ d) : gateMass n w b e d = 0 := by
  obtain ⟨C,_,h⟩ := high_bound n w hb e
  have hu : gateMass n w b e d ≤ Pstd (highSafe n w b (-d) e) := by
    simpa only [neg_neg] using (gate_sandwich n w b he (-d)).2
  have hz : Tendsto (fun r : ℝ => C*r) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul C
  suffices hv : (gateMass n w b e d).toReal ≤ 0 by
    rw [← ENNReal.ofReal_toReal (gate_finite n w b e d),ENNReal.ofReal_eq_zero.mpr hv]
  apply ge_of_tendsto hz
  filter_upwards [self_mem_nhdsWithin,
    (eventually_le_nhds (by norm_num : (0:ℝ) < 1/64)).filter_mono nhdsWithin_le_nhds] with r hr hk
  have hp : 0 < r := hr
  refine (ENNReal.toReal_mono (measure_ne_top Pstd _) (hu.trans (measure_mono ?_))).trans
    ((div_le_iff₀ hp).mp (h hp hk))
  intro x hx i
  exact (hx i).trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by linarith : -d ≤ r) (Nat.cast_nonneg _))) le_rfl)
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinGateQuotient -/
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
local instance bCountPalmJoinGateQuotient : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinGateQuotient : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinGateQuotient : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinGateQuotient : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def gateQuotient (n : ℕ) (w : B) (b : ℕ → ℝ) (e : ℝ) (k : ℕ) (d : ℝ) :=
  ((gateResidue n w b e (-d) k).toReal - (gateResidue n w b e d k).toReal)/d

theorem gateQuotient_limit (n : ℕ) (w : B) (b : ℕ → ℝ) {e : ℝ} (he : 0 < e) (k : ℕ) :
    ∃ v : ℝ, Tendsto (gateQuotient n w b e k) (𝓝[>] 0) (𝓝 v) := by
  choose f hf using gateSlope_limit b e k
  have hi (d : ℝ) : (gateResidue n w b e d k).toReal =
      ∫ x, alive 0 (gatePath b e d (highPath n w x)) k ∂Pstd := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => alive_pos _ _ _)
      (gate_read n w b e d k).aestronglyMeasurable]
    rfl
  have hq : gateQuotient n w b e k = fun d => ∫ x, gateSlope b e k (highPath n w x) d ∂Pstd := by
    ext d
    unfold gateQuotient gateSlope
    rw [integral_div,integral_sub (gate_int n w b e (-d) k) (gate_int n w b e d k),hi,hi]
  rw [hq]
  refine ⟨∫ x, f (highPath n w x) ∂Pstd,
    tendsto_integral_filter_of_dominated_convergence (fun _ => 2*(k:ℝ)/e) ?_ ?_
      (integrable_const _) (ae_of_all _ fun _ => hf _)⟩
  · exact Eventually.of_forall fun d =>
      (((gate_read n w b e (-d) k).sub (gate_read n w b e d k)).div_const d).aestronglyMeasurable
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact ae_of_all _ fun _ => gateSlope_bound b he k _ hd

def gateRate (n : ℕ) (w : B) (b : ℕ → ℝ) (e : ℝ) (k : ℕ) (d : ℝ) :=
  gateQuotient n w b e (k+1) d - gateQuotient n w b e k d

theorem gateRate_limit (n : ℕ) (w : B) (b : ℕ → ℝ) {e : ℝ} (he : 0 < e) (k : ℕ) :
    ∃ v : ℝ, Tendsto (gateRate n w b e k) (𝓝[>] 0) (𝓝 v) := by
  obtain ⟨v,hv⟩ := gateQuotient_limit n w b he (k+1)
  obtain ⟨u,hu⟩ := gateQuotient_limit n w b he k
  exact ⟨v-u,hv.sub hu⟩
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end
