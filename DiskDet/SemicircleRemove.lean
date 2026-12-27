import DiskDet.SemicircleAgreement

/-! # Remove the pole and the two barriers in the joint comparison -/
open MeasureTheory Filter Topology Set Real
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.Chart UniformEmbedding Barrier
local notation "Ω" => FreeSample
local notation "Pstd" => Loops.coordinateLaw 1
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 110000
variable (B : SmoothBasis) {a b C : ℝ} {l : ℕ}
variable {g : Boundary → ℝ≥0∞} {m : ℕ → ℕ} {u : ℕ → ℝ}

theorem raw_window_loss (a C : ℝ) (n : ℕ) (hg : Measurable g) (hg' : ∀ z, g z ≤ 1) :
    (∫⁻ x, edist (Barrier.reading a n g x) (Barrier.reading a n ((chartWindow C).indicator g) x) ∂Pstd) ≤
      arcLaw (chartWindow C)ᶜ := by
  let S := chartWindow C
  let F := Sᶜ.indicator g
  have hS : MeasurableSet S := chartWindow_meas C
  have hF := hg.indicator hS.compl
  have hF' (z) : F z ≤ 1 := by
    by_cases hz : z ∈ S <;> simp [F,hz,hg' z]
  have hd (x) : Barrier.raw a n g x = Barrier.raw a n (S.indicator g) x + Barrier.raw a n F x := by
    unfold Barrier.raw
    rw [← lintegral_add_left (hg.indicator hS)]
    apply lintegral_congr
    intro z
    by_cases hz : z ∈ S <;> simp [F,hz]
  have he (x) : edist (Barrier.reading a n g x) (Barrier.reading a n ((chartWindow C).indicator g) x) =
      Barrier.raw a n F x := by
    rw [Barrier.reading,Barrier.reading,hd,ENNReal.toReal_add (raw_finite _ _ (window_unit C hg') x)
      (raw_finite _ _ hF' x),edist_dist,Real.dist_eq]
    change ENNReal.ofReal |(Barrier.raw a n (S.indicator g) x).toReal + (Barrier.raw a n F x).toReal -
      (Barrier.raw a n (S.indicator g) x).toReal| = _
    rw [add_sub_cancel_left,abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (raw_finite _ _ hF' x)]
  simp_rw [he]
  have hm : Measurable (fun p : (ℕ → ℝ) × Boundary =>
      ENNReal.ofReal (W a n p.1 p.2) * F p.2) :=
    (Wmeas _ _).ennreal_ofReal.mul (hF.comp measurable_snd)
  change (∫⁻ x, Barrier.raw a n F x ∂Pstd) ≤ _
  simp_rw [raw_repr a n (show Measurable F from hF)]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine le_trans (b := ∫⁻ z, F z ∂arcLaw) (lintegral_mono ?_) ?_
  · intro z
    change (∫⁻ x, ENNReal.ofReal (W a n x z) * F z ∂Pstd) ≤ F z
    rw [lintegral_mul_const' _ _ ((hF' z).trans_lt ENNReal.one_lt_top).ne,Wmean,one_mul]
  · unfold F
    rw [lintegral_indicator hS.compl]
    exact (lintegral_mono (μ := arcLaw.restrict Sᶜ) (g := fun _ => 1) hg').trans
      (by simp [S])

include B in
theorem radial_price (ha : 0 < a) (hab : a < b) (C : ℝ) (l n : ℕ)
    (hg : Measurable g) (hg' : ∀ z, g z ≤ 1) :
    (∫⁻ ω, edist (Barrier.reading a n g ω.2) (radialSegment a b C l n (edgeTest g) ω).toReal ∂freeSource) ≤
      lossTail a b l + lineLaw (Ioc (-C) C)ᶜ := by
  let f := (chartWindow C).indicator g
  have hf := hg.indicator (chartWindow_meas C)
  have hs : arcLaw (chartWindow C)ᶜ = lineLaw (Ioc (-C) C)ᶜ := by
    rw [← lineLaw_map B,Measure.map_apply edge_cont.measurable (chartWindow_meas C).compl]
    congr 1
    ext x
    simp [edge_window]
  have hm : Measurable (fun x => edist (Barrier.reading a n g x) (Barrier.retained a b l n f x)) :=
    (raw_meas _ _ hg).ennreal_toReal.edist (Barrier.test_meas _ _ _ _ hf).ennreal_toReal
  have hp : MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd :=
    measurePreserving_snd
  simp_rw [radialSegment_eq B]
  refine (hp.lintegral_comp hm).le.trans ?_
  apply le_trans (lintegral_mono (μ := Pstd) (fun x =>
    edist_triangle (Barrier.reading a n g x) (Barrier.reading a n f x) (Barrier.retained a b l n f x)))
  have he : Measurable (fun x => edist (Barrier.reading a n g x) (Barrier.reading a n f x)) :=
    (raw_meas _ _ hg).ennreal_toReal.edist (raw_meas _ _ hf).ennreal_toReal
  rw [lintegral_add_left he,← hs,add_comm (lossTail a b l)]
  exact add_le_add (raw_window_loss a C n hg hg') (close_expected ha hab l n hf (window_unit C hg'))

/-- Arbitrary deterministic sequences of semicircle radii and radial indices
can be compared on the original product Gaussian space. -/
theorem wick_radial_mean (ha : 0 < a) (ha' : a < 2)
    (hg : Measurable g) (hg' : ∀ z, g z ≤ 1) (hp' : ∀ i, 0 < u i)
    (hu : Tendsto u atTop (𝓝[>] 0)) (hm : Tendsto m atTop atTop) :
    Tendsto (fun i => ∫⁻ ω, edist (wickReading B a (u i) g ω)
      (Barrier.reading a (m i) g ω.2) ∂freeSource) atTop (𝓝 0) := by
  obtain ⟨b,hab,hb⟩ := choose_barrier ha ha'
  rw [← limsup_zero]
  apply le_antisymm _ (zero_le _)
  have hp := (loss_zero hab).add pole_tail
  rw [zero_add] at hp
  have hz := hp.add hp
  rw [zero_add] at hz
  apply ge_of_tendsto hz
  filter_upwards [(pair_zero hb).eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ⊤ from bot_lt_top))]
    with l hfin
  let c := lossTail a b l + lineLaw (Ioc (-(l:ℝ)) l)ᶜ
  have hq := cross_mean_distance B ha hab hb (Nat.cast_nonneg l) (l := l)
    (ne_of_lt hfin) hg hg' hp' hu hm
  have he := ((hq.const_add c).add_const c).limsup_eq
  rw [add_zero] at he
  apply le_trans _ he.le
  refine limsup_le_limsup ?_
  apply Eventually.of_forall
  intro i
  let F := fun ω => (lineTest B a (u i) (g ∘ edge) ω).toReal
  let G := fun ω => (retainedTest B a b l (u i) l (edgeTest g) ω).toReal
  let H := fun ω => (radialSegment a b l l (m i) (edgeTest g) ω).toReal
  let R := fun ω : Ω => Barrier.reading a (m i) g ω.2
  have hf := hg.comp edge_cont.measurable
  have h₁ : Measurable (fun ω => edist (F ω) (G ω)) :=
    (lineTest_meas B (hp' i) a hf).ennreal_toReal.edist
      (retainedTest_meas B (hp' i) _ _ _ _ (edgeTest_meas hg)).ennreal_toReal
  have h₂ : Measurable (fun ω => edist (R ω) (H ω)) :=
    ((raw_meas _ _ hg).ennreal_toReal.comp measurable_snd).edist
      (radialSegment_meas _ _ _ _ _ (edgeTest_meas hg)).ennreal_toReal
  refine le_trans (b := ∫⁻ ω, edist (F ω) (G ω) + edist (G ω) (H ω) +
    edist (R ω) (H ω) ∂freeSource) (lintegral_mono_ae ?_) ?_
  · filter_upwards [wickReading_ae B a (hp' i) hg] with ω hω
    change edist (wickReading B a (u i) g ω) (R ω) ≤ _
    rw [hω,edist_comm (R ω) (H ω)]
    exact (edist_triangle _ (H ω) _).trans (add_le_add (edist_triangle _ (G ω) _) le_rfl)
  · rw [lintegral_add_right _ h₂,lintegral_add_left h₁]
    exact add_le_add (add_le_add (mean_price B ha hab (hp' i) l l hf (fun x => hg' (edge x))) le_rfl)
      (radial_price B ha hab l l (m i) hg hg')

end DiskDet.Semicircle
end
