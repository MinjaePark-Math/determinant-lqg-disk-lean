import DiskDet.PalmTrioDecay

/-! Uniform fractional moments of the rescaled free circle chaos.
The one-point Palm estimate keeps the grid height explicit. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Palm.MarkLimit
open RadialPairMoment UniformEmbedding HarmonicMass RadialMeasure HarmonicKernel MobiusChart
open Sobolev RadialWeak NearCritical Block
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 140000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local instance : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance : Nonempty B := ⟨unitMark⟩
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

theorem circle_grid_growth :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ m : ℕ, ∀ {a : ℝ} (ha : 0 < a) (hb : a < 2), 2-a ≤ 1/128 →
      (∫⁻ x in goodGrid m, sizeOfChaos (sub_limit ha hb) x ∂Pstd) ≤
        ENNReal.ofReal (2-a) * (C * ENNReal.ofReal (exp (3/64*(m:ℝ)))) := by
  obtain ⟨C,hf,hg⟩ := grid_single
  refine ⟨C,hf,?_⟩
  intro m a ha hb hd
  let D := C * ENNReal.ofReal (exp (3/64*(m:ℝ)))
  have hc (z : B) (d : ℝ) (hp : 0 < d) (hu : d ≤ 1/128) :
      Pstd (readAt z ⁻¹' survive m d) ≤ ENNReal.ofReal d * D := by
    refine (measure_mono ?_).trans ((hg z hp hu m (by positivity)).trans ?_)
    · intro x hx i
      have h : readAt z x i ≤ fence m i + d*i := hx i
      unfold readAt fence at h
      unfold gridLine
      linarith
    · unfold D
      rw [mul_comm C (ENNReal.ofReal d),mul_assoc]
      gcongr
      norm_num
  let F := (goodRoot m (2-a)).indicator (1 : B × Ω → ℝ≥0∞)
  have hh : (∫⁻ z, ∫⁻ x, F (netProbes.seen (x,z)) ∂Pstd ∂mCircle) ≤ ENNReal.ofReal (2-a)*D := by
    refine le_trans (b := ∫⁻ _ : B, ENNReal.ofReal (2-a)*D ∂mCircle)
      (lintegral_mono ?_) (by simp)
    intro z
    refine le_trans ?_ (hc z _ (sub_pos.mpr hb) hd)
    rw [← lintegral_indicator_one (readAt_meas z (survive_meas m (2-a)))]
    apply lintegral_mono
    intro x
    dsimp only
    by_cases h : readAt z x ∈ survive m (2-a)
    · unfold F
      rw [indicator_of_mem ((goodRoot_seen _ _ _ _).mpr h),indicator_of_mem (mem_preimage.mpr h)]
      exact le_rfl
    · unfold F
      rw [indicator_of_notMem (mt (goodRoot_seen _ _ _ _).mp h)]
      exact zero_le _
  have hm : Measurable F := measurable_one.indicator (goodRoot_meas m _)
  rw [← netProbes.rooted_integral ha hb hm] at hh
  rw [← lintegral_indicator (goodGrid_meas m)]
  refine (lintegral_mono ?_).trans hh
  intro x
  by_cases hx : x ∈ goodGrid m
  · rw [indicator_of_mem hx]
    have he (z : B) : F (netProbes.cleared a 1 (x,z)) = 1 :=
      indicator_of_mem (goodRoot_clear ha hb hx z) _
    simp only [he,lintegral_const,one_mul,sizeOfChaos,le_refl]
  rw [indicator_of_notMem hx]
  exact zero_le _

theorem circle_fractional :
    ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ {a : ℝ} (ha : 0 < a) (hb : a < 2), 2-a ≤ 1/128 →
      (∫⁻ x, sizeOfChaos (scaledChaos ha hb) x ^ (3/4:ℝ) ∂Pstd) ≤ D := by
  obtain ⟨C,hC,hgrid⟩ := circle_grid_growth
  obtain ⟨D,hD,hd⟩ := fractional_moment hC
  refine ⟨D,hD,?_⟩
  intro a ha hb hh
  refine hd (size_meas (scaled_meas ha hb)) (fun x => measure_ne_top _ _) ?_
  intro m
  change (∫⁻ x in goodGrid m, (criticalScale a:ℝ≥0∞) *
    sizeOfChaos (sub_limit ha hb) x ∂Pstd) ≤ _
  rw [lintegral_const_mul _ (size_meas (sub_measurable_limit ha hb))]
  refine (mul_le_mul_of_nonneg_left (hgrid m ha hb hh) (zero_le _)).trans ?_
  have hp := sub_pos.mpr hb
  rw [← mul_assoc,show (criticalScale a:ℝ≥0∞) = ENNReal.ofReal (1/(2*(2-a))) by rfl,
    ← ENNReal.ofReal_mul (by positivity)]
  apply mul_le_of_le_one_left (zero_le _)
  apply ENNReal.ofReal_le_one.mpr
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

end DiskDet.TripleAction.Palm.MarkLimit
