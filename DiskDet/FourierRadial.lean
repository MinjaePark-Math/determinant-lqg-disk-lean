import DiskDet.RadialNoise

/-! # Reduction of radial chaos to the original independent Fourier noise -/
open MeasureTheory Complex Set Metric Filter InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicKernel

namespace Chart
open HarmonicMass HalfPlane
local notation "Pstd" => Loops.coordinateLaw 1
attribute [local instance] prob_std

variable (c : Chart) {ι : Type} [Fintype ι]

open UniformEmbedding ProbabilityTheory

def fourier (r : ℝ) (x : ℕ → ℝ) (z : Boundary) :=
  field (clean x) (radialPoint r z)

theorem measurable_fourier {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    Measurable (Function.uncurry (fourier r)) := by
  let F := fun (n : ℕ) (s : (ℕ → ℝ) × Boundary) =>
    ∑ j ∈ Finset.range n, clean s.1 j * mode j ((r : ℂ) * s.2.val)
  have hm (n) : Measurable (F n) := by
    apply Finset.measurable_sum
    intro j _
    exact ((measurable_pi_apply j).comp (measurable_clean.comp measurable_fst)).mul
      ((continuous_mode j).measurable.comp (measurable_const.mul
        (measurable_subtype_coe.comp measurable_snd)))
  apply measurable_of_tendsto_metrizable' atTop hm
  apply tendsto_pi_nhds.mpr
  intro s
  have h := (field_locally (clean_weight s.1)).hasSum (radialPoint r s.2).property
  change Tendsto (fun n => F n s) atTop (𝓝 (field (clean s.1) (radialPoint r s.2)))
  simpa only [F,radialPoint_eq hr hr'] using h.tendsto_sum_nat

theorem continuous_fourier {r : ℝ} (hr : 0 < r) (hr' : r < 1) (x : ℕ → ℝ) :
    Continuous (fourier r x) := by
  have hc : ContinuousOn (field (clean x)) D := fun z hz =>
    ((field_harmonic (clean_weight x) z hz).1.continuousAt).continuousWithinAt
  have ha : Continuous (fun z : Boundary => (radialPoint r z).val) := by
    simp_rw [radialPoint_eq hr hr']
    fun_prop
  exact hc.comp_continuous ha (fun z => (radialPoint r z).property)

def observed (B : SmoothBasis) (q r : ℝ) (h : H0) := fourier r (noise B q h)

theorem measurable_observed (B : SmoothBasis) (q : ℝ) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    Measurable (Function.uncurry (observed B q r)) := by
  let T : H0 × Boundary → (ℕ → ℝ) × Boundary := fun z => (noise B q z.1,z.2)
  have ht : Measurable T := ((measurable_noise B q).comp measurable_fst).prodMk measurable_snd
  change Measurable (Function.uncurry (fourier r) ∘ T)
  exact (measurable_fourier hr hr').comp ht

theorem observed_eq (B : SmoothBasis) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) (z : Boundary) :
    ∀ᵐ h ∂diskLaw B p q, observed B q r h z = radial B q r h z := by
  have ho : Measurable (fun h => observed B q r h z) := by
    change Measurable (Function.uncurry (observed B q r) ∘ (fun h => (h,z)))
    exact (measurable_observed B q hr hr').comp (measurable_id.prodMk measurable_const)
  have hv : Measurable (fun h => radial B q r h z) := by
    change Measurable (Function.uncurry (radial B q r) ∘ (fun h => (h,z)))
    exact (measurable_radial B q hr hr').comp (measurable_id.prodMk measurable_const)
  rw [← (assemble_law B hp hq).map_eq]
  apply (ae_map_iff (measurable_assemble p q).aemeasurable (measurableSet_eq_fun ho hv)).mpr
  unfold samples
  filter_upwards [noise_samples B p hq,reading_samples B p hq,
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae clean_ae)]
    with s hn he hc
  rw [observed,fourier,hn,hc,radial,he]

theorem fourier_gaussian {r s : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hs : 1 - r^2 = Real.exp (-s)) (z : Boundary) :
    (Pstd).map (fun x => fourier r x z) = gaussianReal 0 (2 * s).toNNReal := by
  rw [← radial_variance hr hr' hs z,
    ← field_gaussian (mem_ball_zero_iff.mp (radialPoint r z).property)]
  apply Measure.map_congr
  filter_upwards [clean_ae] with x hx
  rw [fourier,hx]

def data_of_fourier (B : SmoothBasis) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (m : Measure Boundary) [IsProbabilityMeasure m]
    (hc : ∀ a : ℝ, 0 < a → a < 2 → FullSupportChaos Pstd m fourier a) :
    RadialData (diskLaw B p q) q change move where
  qpos := hq
  m := m
  prob_m := inferInstance
  c := constantPart B
  mc := measurable_constantPart B
  k := (mass q)⁻¹
  P := positive B p q
  prob := prob_positive B hp hq
  restr := rfl
  H := observed B q
  meas _ hr hr' := measurable_observed B q hr hr'
  gauss r s hr hr' hs z := by
    have hm : Measurable (fun x => fourier r x z) := by
      change Measurable (Function.uncurry (fourier r) ∘ (fun x => (x,z)))
      exact (measurable_fourier hr hr').comp (measurable_id.prodMk measurable_const)
    change (positive B p q).map ((fun x => fourier r x z) ∘ noise B q) = _
    rw [← Measure.map_map hm (measurable_noise B q),(noise_law B hp hq).map_eq,
      fourier_gaussian hr hr' hs]
  chaos a ha ha' := (hc a ha ha').pullback (noise_law B hp hq)
  rotation u hu := ⟨rotate u hu,rotation_constant B hp hq u hu,rotate_move u hu⟩
  translation r s hr hr' hs z := by
    refine ⟨translate (radialPoint r z),?_,fun x => ?_⟩
    · filter_upwards [translation_constant B hp hq hr hr' hs z,
        observed_eq B hp hq hr hr' z] with h he hv
      rw [hv]
      exact he
    · simpa only [radialPoint_eq hr hr'] using translate_move (radialPoint r z) x

theorem marked_from_fourier (B : SmoothBasis) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {m : Measure Boundary} [IsProbabilityMeasure m]
    (hc : ∀ a : ℝ, 0 < a → a < 2 → FullSupportChaos Pstd m fourier a)
    (hmark : Marked (diskLaw B p q) change move) : 2 ≤ q :=
  hmark.charge_ge_two (data_of_fourier B hp hq m hc)

end Chart
end DiskDet.Sobolev

