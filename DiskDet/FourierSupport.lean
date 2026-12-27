import DiskDet.OpenTests
import DiskDet.FourierTail

/-! # Full support of any nontrivial subsequential radial chaos limit

For a positive test supported on a given open arc, vanishing of its
integral is detected by a limsup after deleting any finite initial
block. This does not require convergence for the truncated noise.
-/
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
open scoped NNReal ENNReal BoundedContinuousFunction

open CircleSupport

variable {m : Measure Boundary} [IsFiniteMeasure m] {a : ℝ}
    {r : ℕ → ℝ} {C : (ℕ → ℝ) → FiniteMeasure Boundary}

theorem tail_open (hr : ∀ k, 0 < r k ∧ r k < 1)
    (hl : ∀ᵐ x ∂Pstd, Tendsto (fun k => radialMeasure m a (hr k).1 (hr k).2 x)
      atTop (𝓝 (C x))) (U : Set Boundary) (ho : IsOpen U) (n : ℕ) :
    ∃ t : Set (ℕ → ℝ), MeasurableSet[⨆ j ≥ n, coordSpace j] t ∧
      {x | (C x : Measure Boundary) U = 0} =ᵐ[Pstd] t := by
  obtain ⟨f,hf⟩ := open_test ho
  let I := fun (k : ℕ) (x : ℕ → ℝ) =>
    ∫⁻ z, (f z : ℝ≥0∞) ∂(radialMeasure m a (hr k).1 (hr k).2 x : Measure Boundary)
  have hm (k) : Measurable (I k) :=
    (Measure.measurable_lintegral f.continuous.measurable.coe_nnreal_ennreal).comp
      (measurable_radialMeasure m a (hr k).1 (hr k).2)
  have hs : Measurable (fun y => limsup (fun k => I k y) atTop) := Measurable.limsup hm
  refine ⟨{x | limsup (fun k => I k (dropModes n x)) atTop = 0},
    (hs.comp (measurable_dropModes n)) (measurableSet_singleton 0),?_⟩
  filter_upwards [hl,weighted_ae] with x hlim hx
  have hi := FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hlim f
  obtain ⟨b,hb,h⟩ := compare_density a n hx
  change ((C x : Measure Boundary) U = 0) = (limsup (fun k => I k (dropModes n x)) atTop = 0)
  apply propext
  rw [hf,limsup_zero]
  constructor
  · intro hzero
    rw [hzero] at hi
    exact squeeze_zero b (fun k => bound_test m f a (hr k).1 (hr k).2 hb
      (fun z => (h (r k) z).2)) hi
  · intro hz
    exact tendsto_nhds_unique hi (squeeze_zero b (fun k =>
      bound_test m f a (hr k).1 (hr k).2 hb (fun z => (h (r k) z).1)) hz)

theorem radial_rotation (hr : ∀ k, 0 < r k ∧ r k < 1)
    (hb : ∀ u, MeasurePreserving (CircleSupport.rotate u) m m)
    (hm : Measurable (fun x => (C x : Measure Boundary)))
    (hl : ∀ᵐ x ∂Pstd, Tendsto (fun k => radialMeasure m a (hr k).1 (hr k).2 x)
      atTop (𝓝 (C x))) (u : Boundary) :
    (Pstd).map (fun x => (C x : Measure Boundary).map (CircleSupport.rotate u)) =
      (Pstd).map (fun x => (C x : Measure Boundary)) := by
  refine rotation_invariance_of_limit hm hl ?_ u
  apply radial_covariance (l := fun k => timeAt (r k)) (r := r)
    (H := fourier) (a := a) (fun k _ => rfl)
    (fun k x => (continuous_fourier (hr k).1 (hr k).2 x).measurable) hb
  intro v
  obtain ⟨T,hT,he⟩ := rotate_fourier v
  refine ⟨T,hT,fun k => ?_⟩
  filter_upwards [he] with x hx
  exact hx _ (hr k).1 (hr k).2

theorem fourier_support (hr : ∀ k, 0 < r k ∧ r k < 1)
    (hb : ∀ u, MeasurePreserving (CircleSupport.rotate u) m m)
    (hm : Measurable (fun x => (C x : Measure Boundary)))
    (hl : ∀ᵐ x ∂Pstd, Tendsto (fun k => radialMeasure m a (hr k).1 (hr k).2 x)
      atTop (𝓝 (C x))) (hp : 0 < (Pstd) {x | (C x : Measure Boundary) univ ≠ 0}) :
    ∀ᵐ x ∂Pstd, (C x : Measure Boundary).IsOpenPosMeasure := by
  letI : SecondCountableTopology Boundary :=
    (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
  exact full_support_of_tail_versions hm CircleSupport.rotate continuous_rotate transitive_rotate
    (radial_rotation hr hb hm hl) hp coordSpace coord_le coord_independent
    (fun U ho _ => tail_open hr hl U ho)

end Chart
end DiskDet.Sobolev

