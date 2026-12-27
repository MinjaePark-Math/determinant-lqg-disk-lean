import DiskDet.RecoverySubcriticalCircle
import DiskDet.CircleProcessLaw
import DiskDet.SemicircleSubcriticalIdentity

/-! # Subcritical length on a common Gaussian sample

The semicircle construction uses normalized Haar measure on the circle.
The three-point construction uses the image of normalized Lebesgue measure
on an angle interval. The two constructions also make different choices
of versions of the harmonic field and of the limiting chaos. Here we
identify all three choices before normalizing the length.
-/
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.Chart UniformEmbedding
open CircleSupport (continuous_rotate)
open RadialPairMoment (mCircle)
open TripleAction (circle_integral_rotate sub_limit sub_converges)
local notation "Pstd" => Loops.coordinateLaw 1
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance : Nonempty Boundary := ⟨pole⟩
local instance : SecondCountableTopology Boundary :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000

/-- The two choices of reference probability on the circle agree by averaging
a test function over rotations in either order. -/
theorem arcLaw_eq_mCircle : arcLaw = mCircle := by
  have hm (u : Boundary) : mCircle.map (CircleSupport.rotate u) = mCircle := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_map (continuous_rotate u).measurable.aemeasurable f.continuous.aestronglyMeasurable]
    exact circle_integral_rotate u f.continuous
  apply Measure.ext_of_lintegral
  intro f hf
  have ha (u : Boundary) : (∫⁻ z, f (CircleSupport.rotate u z) ∂arcLaw) = ∫⁻ z, f z ∂arcLaw := by
    rw [← lintegral_map hf (continuous_rotate u).measurable, (arc_rotation u).map_eq]
  have hb (z : Boundary) : (∫⁻ u, f (CircleSupport.rotate u z) ∂mCircle) = ∫⁻ u, f u ∂mCircle := by
    have he (u : Boundary) : CircleSupport.rotate u z = CircleSupport.rotate z u :=
      Subtype.ext (mul_comm u.val z.val)
    simp_rw [he]
    rw [← lintegral_map hf (continuous_rotate z).measurable, hm]
  have hc : Continuous (fun p : Boundary × Boundary => CircleSupport.rotate p.1 p.2) := by
    unfold CircleSupport.rotate
    fun_prop
  have he := lintegral_lintegral_swap (μ := mCircle) (ν := arcLaw)
    (f := fun u z => f (CircleSupport.rotate u z)) (hf.comp hc.measurable).aemeasurable
  simpa only [ha, hb, lintegral_const, measure_univ, mul_one] using he

/-- One event of probability one works simultaneously for every exponent
and every radius in the open unit interval. -/
theorem radial_cutoffs_eq :
    ∀ᵐ x ∂Pstd, ∀ (a r : ℝ) (hr : 0 < r) (hr' : r < 1),
      radialMeasure arcLaw a hr hr' x = RadialMeasure.cutoff a r ⟨hr.le,hr'⟩ x := by
  filter_upwards [clean_ae, RadialMeasure.regular_ae] with x hx he a r hr hr'
  have hd : density a r x = RadialMeasure.W a r x := by
    funext z
    simp only [density, Chart.fourier, hx, radialPoint_eq hr hr', RadialMeasure.W,
      RadialMeasure.radial_eq he ⟨hr.le,hr'⟩, timeAt, RadialMeasure.time]
  apply Subtype.ext
  change arcLaw.withDensity (fun z => ENNReal.ofReal (density a r x z)) =
    mCircle.withDensity (fun z => ENNReal.ofReal (RadialMeasure.W a r x z))
  rw [arcLaw_eq_mCircle, hd]

open Barrier
variable {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 2)

/-- The radial limits in the two constructions are equal almost surely
on the original probability space of harmonic Fourier coefficients. -/
theorem circle_eq_sub_limit : Shift.circle ha =ᵐ[Pstd] sub_limit ha.1 ha.2 := by
  apply Shift.circle_unique ha
  intro u hu
  obtain ⟨k,hk,h⟩ := sub_converges ha.1 ha.2 R (fun n => ⟨(Rpos n).le,Rlt n⟩) R_top u hu
  refine ⟨k,hk,?_⟩
  filter_upwards [h, radial_cutoffs_eq] with x hx he
  simp only [Barrier.approx, he]
  exact hx

theorem radialCircle_eq_sub_limit :
    ∀ᵐ ω ∂freeSource, radialCircle ha ω = sub_limit ha.1 ha.2 ω.2 := by
  have hp : MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd := measurePreserving_snd
  exact hp.quasiMeasurePreserving.ae (circle_eq_sub_limit ha)

variable (B : SmoothBasis) {v r : ℕ → ℝ}

/-- The unnormalized length in the half-plane chart retains the deterministic
factor from the variance and the change of boundary coordinate. -/
theorem arcLength_sub_limit (hv : ∀ n, 0 < v n) (ht : Tendsto v atTop (𝓝[>] 0)) :
    CriticalLength.InProbability freeSource (fun n => arcLength B a (v n))
      (fun ω => stretch a 0 • sub_limit ha.1 ha.2 ω.2) := by
  intro u hu
  obtain ⟨s,hs,h⟩ := subcritical_arcLength_weak B ha hv ht u hu
  refine ⟨s,hs,?_⟩
  filter_upwards [h, radialCircle_eq_sub_limit ha] with ω hω he
  rw [← he]
  exact hω

theorem normalized_arcLength_sub_limit (hv : ∀ n, 0 < v n) (ht : Tendsto v atTop (𝓝[>] 0)) :
    CriticalLength.InProbability freeSource (fun n ω => (arcLength B a (v n) ω).normalize)
      (fun ω => (sub_limit ha.1 ha.2 ω.2).normalize) := by
  intro u hu
  obtain ⟨s,hs,h⟩ := normalized_subcritical_arcLength_weak B ha hv ht u hu
  refine ⟨s,hs,?_⟩
  filter_upwards [h, radialCircle_eq_sub_limit ha] with ω hω he
  rw [← he]
  exact hω

/-- The normalized semicircle and radial approximations converge jointly to
the same measure. The two scales may approach their limits at arbitrary rates. -/
theorem joint_normalized_arcLength_radial (hv : ∀ n, 0 < v n) (ht : Tendsto v atTop (𝓝[>] 0))
    (hr : ∀ n, r n ∈ Ico (0:ℝ) 1) (hl : Tendsto r atTop (𝓝 1)) :
    CriticalLength.InProbability freeSource
      (fun n ω => ((arcLength B a (v n) ω).normalize,
        (RadialMeasure.cutoff a (r n) (hr n) ω.2).normalize))
      (fun ω => ((sub_limit ha.1 ha.2 ω.2).normalize, (sub_limit ha.1 ha.2 ω.2).normalize)) := by
  have hp : MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd := measurePreserving_snd
  intro u hu
  obtain ⟨s,hs,h⟩ := normalized_arcLength_sub_limit ha B hv ht u hu
  obtain ⟨k,hk,hk'⟩ := sub_converges ha.1 ha.2 r hr hl (u ∘ s) (hu.comp hs)
  refine ⟨s ∘ k,hs.comp hk,?_⟩
  filter_upwards [h, hp.quasiMeasurePreserving.ae hk', radial_nonzero ha,
    radialCircle_eq_sub_limit ha] with ω hω hrad hz he
  rw [he] at hz
  exact (hω.comp hk.tendsto_atTop).prodMk_nhds
    (FiniteMeasure.tendsto_normalize_of_tendsto hrad hz)

/-- Transfer the near-critical radial limit to the semicircle length. The
ratio between these unnormalized measures varies continuously with the
exponent. The endpoint factor is therefore evaluated at exponent two. -/
theorem nearCritical_lengthLimit {β : ℕ → ℝ} (hβ : ∀ n, β n ∈ Ioo (0:ℝ) 2)
    (ht : Tendsto β atTop (𝓝 2)) {M : (ℕ → ℝ) → FiniteMeasure Boundary}
    (hM : CriticalLength.InProbability Pstd
      (fun n x => TripleAction.criticalScale (β n) • sub_limit (hβ n).1 (hβ n).2 x) M) :
    CriticalLength.InProbability freeSource
      (fun n ω => TripleAction.criticalScale (β n) • lengthLimit (hβ n) ω)
      (fun ω => stretch 2 0 • M ω.2) := by
  have hp : MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd := measurePreserving_snd
  have hc : Continuous (fun b => stretch b 0) := by
    unfold stretch lengthFactor
    fun_prop
  have he := ae_all_iff.mpr (fun n => radialCircle_eq_sub_limit (hβ n))
  intro u hu
  obtain ⟨s,hs,h⟩ := hM u hu
  refine ⟨s,hs,?_⟩
  filter_upwards [hp.quasiMeasurePreserving.ae h, he] with ω hω hw
  apply FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mpr
  intro f
  have htest := FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mp hω f
  have hscale := (hc.tendsto 2).comp ((ht.comp hu.tendsto_atTop).comp hs.tendsto_atTop)
  simp only [lengthLimit, hw, smul_comm (TripleAction.criticalScale _) (stretch _ _),
    FiniteMeasure.smul_testAgainstNN_apply, smul_eq_mul]
  simp only [FiniteMeasure.smul_testAgainstNN_apply, smul_eq_mul] at htest
  exact hscale.mul htest

end DiskDet.Semicircle
end
