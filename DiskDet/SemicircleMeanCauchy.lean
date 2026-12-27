import DiskDet.SemicircleLineTest

/-! # The uncut semicircle measures are Cauchy on the full subcritical interval -/
open MeasureTheory Real Filter Topology Set
open scoped ENNReal
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.Chart UniformEmbedding Barrier
local notation "Ω" => FreeSample
local notation "Pairs" => ℝ × ℝ
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 100000

variable (B : SmoothBasis) {a b r s x y C : ℝ} {k l : ℕ}

variable {f : ℝ → ℝ≥0∞} {u v : ℕ → ℝ}

theorem mean_price (ha : 0 < a) (hab : a < b) (hr : 0 < r) (C : ℝ) (l : ℕ)
    (hf : Measurable f) (hf' : ∀ x, f x ≤ 1) :
    (∫⁻ ω, edist (lineTest B a r f ω).toReal
      (retainedTest B a b C r l (jacTest f) ω).toReal ∂freeSource) ≤
      lossTail a b l + lineLaw (Ioc (-C) C)ᶜ := by
  apply (lintegral_mono_ae (lineTest_close B hr a b C l hf hf')).trans
  have hm : Measurable (fun ω => lineRaw B a r ω (Ioc (-C) C)ᶜ) :=
    (Measure.measurable_coe (measurableSet_Ioc (a := -C) (b := C)).compl).comp
    (lineRaw_meas B hr a)
  have he := congrArg (fun μ : Measure ℝ => μ (Ioc (-C) C)ᶜ) (lineRaw_intensity B hr a)
  simp only [Measure.bind_apply measurableSet_Ioc.compl (lineRaw_meas B hr a).aemeasurable] at he
  rw [lintegral_add_right _ hm]
  exact add_le_add (discarded_total B hr ha hab l) he.le

theorem pole_tail :
    Tendsto (fun n : ℕ => lineLaw (Ioc (-(n:ℝ)) n)ᶜ) atTop (𝓝 0) := by
  let S := fun n : ℕ => (Ioc (-(n:ℝ)) n)ᶜ
  have he (n) : lineLaw (S n) = ∫⁻ x, (S n).indicator (fun _ => (1:ℝ≥0∞)) x ∂lineLaw := by
    rw [lintegral_indicator (measurableSet_Ioc.compl),setLIntegral_const,one_mul]
  change Tendsto (fun n => lineLaw (S n)) atTop (𝓝 0)
  simp_rw [he]
  rw [show (0:ℝ≥0∞) = ∫⁻ _ : ℝ, (0:ℝ≥0∞) ∂lineLaw by simp]
  refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
    (fun n => measurable_const.indicator measurableSet_Ioc.compl) ?_ (by simp) ?_
  · exact fun n => ae_of_all _ fun x => by by_cases h : x ∈ S n <;> simp [h]
  apply ae_of_all
  intro x
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop |x|)] with n hn
  have h : x ∉ S n := not_not.mpr ⟨(abs_lt.mp hn).1,(abs_lt.mp hn).2.le⟩
  exact (indicator_of_notMem h _).symm

theorem lineTest_cauchy (ha : 0 < a) (ha' : a < 2)
    (hf : Measurable f) (hf' : ∀ x, f x ≤ 1)
    (hu : Tendsto u atTop (𝓝[>] 0)) (hv : Tendsto v atTop (𝓝[>] 0)) :
    Tendsto (fun i => ∫⁻ ω, edist (lineTest B a (u i) f ω).toReal
      (lineTest B a (v i) f ω).toReal ∂freeSource) atTop (𝓝 0) := by
  obtain ⟨b,hab,hb⟩ := choose_barrier ha ha'
  rw [← limsup_zero]
  apply le_antisymm _ (zero_le _)
  have hp := (loss_zero hab).add pole_tail
  rw [zero_add] at hp
  have hz := hp.add hp
  rw [zero_add] at hz
  apply ge_of_tendsto hz
  apply Eventually.of_forall
  intro l
  let c := lossTail a b l + lineLaw (Ioc (-(l:ℝ)) l)ᶜ
  have hq := retained_mean_distance B ha hab hb (Nat.cast_nonneg l) l
    (jacTest_meas hf) (jacTest_unit hf') hu hv
  have he := ((hq.const_add c).add_const c).limsup_eq
  rw [add_zero] at he
  apply le_trans _ he.le
  refine limsup_le_limsup ?_
  filter_upwards [small hu,small hv] with i hi hj
  let F := fun r ω => (lineTest B a r f ω).toReal
  let G := fun r ω => (retainedTest B a b l r l (jacTest f) ω).toReal
  have h (ω) : edist (F (u i) ω) (F (v i) ω) ≤
      edist (F (u i) ω) (G (u i) ω) + edist (G (u i) ω) (G (v i) ω) +
      edist (F (v i) ω) (G (v i) ω) := by
    rw [edist_comm (F (v i) ω) (G (v i) ω)]
    exact (edist_triangle _ (G (v i) ω) _).trans (add_le_add (edist_triangle _ (G (u i) ω) _) le_rfl)
  have hM (r : ℝ) (hr : 0 < r) : Measurable (fun ω => edist (F r ω) (G r ω)) :=
    (lineTest_meas B hr a hf).ennreal_toReal.edist
      (retainedTest_meas B hr a b l l (jacTest_meas hf)).ennreal_toReal
  apply le_trans (lintegral_mono (μ := freeSource) h)
  rw [lintegral_add_right _ (hM _ hj.1),lintegral_add_left (hM _ hi.1)]
  exact add_le_add (add_le_add (mean_price B ha hab hi.1 l l hf hf') le_rfl)
    (mean_price B ha hab hj.1 l l hf hf')

def wickReading (B : SmoothBasis) (a r : ℝ) (g : Boundary → ℝ≥0∞) (ω : Ω) :=
  (∫⁻ z, g z ∂(wickCircle B a r ω : Measure Boundary)).toReal

theorem wickReading_ae (a : ℝ) (hr : 0 < r) {g : Boundary → ℝ≥0∞} (hg : Measurable g) :
    wickReading B a r g =ᵐ[freeSource] fun ω => (lineTest B a r (g ∘ edge) ω).toReal := by
  filter_upwards [wickCircle_ae B hr a] with ω h
  rw [wickReading,h,lintegral_map hg edge_cont.measurable,lineTest_eq B hr a (hg.comp edge_cont.measurable)]
  rfl

/-- For all subcritical exponents, comparison of any two sequences of
positive radii for every measurable test with values in [0,1]. -/
theorem wickReading_cauchy (ha : 0 < a) (ha' : a < 2)
    {g : Boundary → ℝ≥0∞} (hg : Measurable g) (hg' : ∀ z, g z ≤ 1)
    (hu : Tendsto u atTop (𝓝[>] 0)) (hv : Tendsto v atTop (𝓝[>] 0)) :
    Tendsto (fun i => ∫⁻ ω, edist (wickReading B a (u i) g ω)
      (wickReading B a (v i) g ω) ∂freeSource) atTop (𝓝 0) := by
  apply (lineTest_cauchy B ha ha' (hg.comp edge_cont.measurable) (fun x => hg' (edge x)) hu hv).congr'
  filter_upwards [small hu,small hv] with i hi hj
  apply lintegral_congr_ae
  filter_upwards [wickReading_ae B a hi.1 hg,wickReading_ae B a hj.1 hg] with ω hx hy
  exact congrArg₂ edist hx.symm hy.symm

end DiskDet.Semicircle
end
