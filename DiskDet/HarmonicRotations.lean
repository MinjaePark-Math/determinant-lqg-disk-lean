import DiskDet.FourierWeights

/-! # Rotating all radii with one measure-preserving map of Fourier coefficients -/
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

open UniformEmbedding
open scoped ENNReal

def coeffRead (B : SmoothBasis) (h : H0) (i : ℕ) :=
  (probes B.e B.ortho).harmonic i h

theorem measurable_coeffRead (B : SmoothBasis) : Measurable (coeffRead B) :=
  measurable_pi_lambda _ fun i => ((probes B.e B.ortho).harmonic i).continuous.measurable

theorem coeffRead_ae (B : SmoothBasis) :
    ∀ᵐ x ∂Pstd, coeffRead B (harmonicDistribution x) = x := by
  let P := probes B.e B.ortho
  have hr := FixedBoundary.recover_bulk harmonicImage harmonic_summable P.harmonic P.harmonic_w
    (by norm_num : (0 : ℝ) < 1)
  rw [TwoCharge.standard_source] at hr
  filter_upwards [harmonicDistribution_ae,hr] with x h e
  rw [h]
  exact e

theorem rotate_center (u : Boundary) : (rotate u.val u.property).act 0 = 0 := by
  simp [rotate,act,automorphism]

theorem rotated_harmonic (u : Boundary) :
    (Pstd).map ((rotate u.val u.property).corrected 1) = (Pstd).map harmonicDistribution := by
  let b := rotate u.val u.property
  have ht : b.tilted 1 = Pstd := by
    have h : HalfPlane.tilt 1 (K b.a b.a) ∘ b.scalar =ᵐ[Pstd] (fun _ => (1 : ℝ≥0∞)) := by
      filter_upwards [b.scalar_ae] with x hx
      rw [Function.comp_apply,hx,rotate_center]
      simp [b,rotate,HalfPlane.tilt,K,field_zero]
    rw [tilted, withDensity_congr_ae h]
    exact withDensity_one
  simpa only [ht] using b.corrected_law 1

theorem rotate_fourier (u : Boundary) :
    ∃ T : (ℕ → ℝ) → (ℕ → ℝ), MeasurePreserving T Pstd Pstd ∧
      ∀ᵐ x ∂Pstd, ∀ (r : ℝ), 0 < r → r < 1 → ∀ z : Boundary,
        fourier r (T x) (CircleSupport.rotate u z) = fourier r x z := by
  obtain ⟨B⟩ := has_smooth_basis
  let b := rotate u.val u.property
  let T := coeffRead B ∘ b.corrected 1
  have hl : (Pstd).map (b.corrected 1) = (Pstd).map harmonicDistribution := rotated_harmonic u
  have hm := measurable_coeffRead B
  have hp : MeasurePreserving T Pstd Pstd := by
    refine ⟨hm.comp (b.measurable_corrected 1),?_⟩
    unfold T
    rw [← Measure.map_map hm (b.measurable_corrected 1),hl,
      Measure.map_map hm measurable_harmonicDistribution,
      Measure.map_congr (show coeffRead B ∘ harmonicDistribution =ᵐ[Pstd] id from
        coeffRead_ae B),Measure.map_id]
  have hread : ∀ᵐ x ∂Pstd, harmonicDistribution (T x) = b.corrected 1 x := by
    have hs := measurableSet_eq_fun (measurable_harmonicDistribution.comp hm) measurable_id
    apply (ae_map_iff (b.measurable_corrected 1).aemeasurable hs).mp
    rw [hl]
    apply (ae_map_iff measurable_harmonicDistribution.aemeasurable hs).mpr
    filter_upwards [coeffRead_ae B] with x hx
    exact congrArg harmonicDistribution hx
  refine ⟨T,hp,?_⟩
  filter_upwards [hread,b.corrected_path 1,b.scalar_ae,clean_ae,
    hp.quasiMeasurePreserving.ae clean_ae,hp.quasiMeasurePreserving.ae harmonic_path_ae]
    with x he hc hs hx hy hz r hr hr' z
  let w := radialPoint r (CircleSupport.rotate u z)
  have hv := congrFun hz w
  change pointValue w (harmonicDistribution (T x)) = field (T x) w at hv
  rw [he,pointValue_eq hc.1 hc.2.1] at hv
  have hact : b.act w = radialPoint r z := by
    have hu : u.val * conj u.val = 1 := by
      simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,u.property]
    simp only [w,b,act,automorphism,rotate,radialPoint_eq hr hr',CircleSupport.rotate,
      map_zero,zero_mul,sub_zero,div_one]
    linear_combination (r : ℂ) * z.val * hu
  change field (clean (T x)) w = field (clean x) _
  rw [hy,hx,← hv,transformed,hact,hs,rotate_center]
  simp [K,b,rotate,field_zero]

end Chart
end DiskDet.Sobolev

