import DiskDet.RadialExpectation

/-! # The terminal radius may be arbitrary

We keep the integer grid for barrier evaluations only. The width
of a terminal observation at r is 1 - r².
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

namespace Barrier

namespace Arbitrary

abbrev Radius := Set.Ioo (0:ℝ) 1
def width (r : Radius) := 1 - r.val^2
def tick (n : ℕ) : Radius := ⟨R n,Rpos n,Rlt n⟩
def pt (r : Radius) (z : Boundary) := radialPoint r.val z
def clock (r : Radius) := timeAt r.val
def value (r : Radius) := fourier r.val
def weightAt (a : ℝ) (r : Radius) := density a r.val
def law (a : ℝ) (r : Radius) := radialMeasure arcLaw a r.property.1 r.property.2
def nearOne (s : ℕ → Radius) := Tendsto (fun n => (s n).val) atTop (𝓝 1)

theorem width_pos (r : Radius) : 0 < width r := by
  unfold width
  nlinarith [r.property.1,r.property.2]

theorem width_top {s : ℕ → Radius} (hs : nearOne s) (l : ℕ) :
    ∀ᶠ i in atTop, width (s i) ≤ delta l := by
  have he : Tendsto (fun i => width (s i)) atTop (𝓝 0) := by
    unfold nearOne at hs
    unfold width
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hs.pow 2)
  exact he.eventually (ge_mem_nhds (delta_pos _))

theorem diag_r (r : Radius) (z : Boundary) : K (pt r z) (pt r z) = 2 * clock r :=
  radial_variance r.property.1 r.property.2 (time_spec r.property.1 r.property.2).2 z

theorem value_meas (r : Radius) : Measurable (Function.uncurry (value r)) :=
  measurable_fourier r.property.1 r.property.2
theorem weight_meas (a : ℝ) (r : Radius) : Measurable (Function.uncurry (weightAt a r)) :=
  measurable_density a r.property.1 r.property.2
theorem weight_mean (a : ℝ) (r : Radius) (z : Boundary) :
    (∫⁻ x, ENNReal.ofReal (weightAt a r x z) ∂Pstd) = 1 :=
  mean_density a r.property.1 r.property.2 z
theorem weight_insert (r : Radius) (z : Boundary) (a : ℝ) (x : ℕ → ℝ) :
    insertion (pt r z) (a/2) x = ENNReal.ofReal (weightAt a r x z) := by
  rw [insertion,tilt,diag_r,weightAt,density,weight]
  unfold valAt fourier pt clock
  congr 2
  ring

theorem site_limit {s : ℕ → Radius} (hs : nearOne s) (z : Boundary) :
    Tendsto (fun n => (pt (s n) z).val) atTop (𝓝 z.val) := by
  unfold nearOne at hs
  have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp hs).mul_const z.val
  have he (n) := radialPoint_eq (s n).property.1 (s n).property.2 z
  simp only [pt,he]
  simpa only [Complex.ofReal_one,one_mul,Function.comp_apply] using h

theorem kernel_limit {s t : ℕ → Radius} (hs : nearOne s) (ht : nearOne t)
    {z y : Boundary} (h : z ≠ y) :
    Tendsto (fun i => K (pt (s i) z) (pt (t i) y)) atTop (𝓝 (K z.val y.val)) := by
  have hn := neq_circle (y := y) (show z.val ≠ y.val from fun e => h (Subtype.ext e))
  have h2 := Complex.continuous_conj.continuousAt.tendsto.comp (site_limit ht y)
  exact ((tendsto_const_nhds.sub ((site_limit hs z).mul h2)).norm.log
    (norm_ne_zero_iff.mpr hn)).const_mul _

theorem kernel_interior {s : ℕ → Radius} (hs : nearOne s) (u : D) (y : Boundary) :
    Tendsto (fun i => K u (pt (s i) y)) atTop (𝓝 (K u y.val)) := by
  have hn : u.val ≠ y.val := by
    intro he
    have hu := mem_ball_zero_iff.mp u.property
    rw [he,y.property] at hu
    exact lt_irrefl _ hu
  have h2 := Complex.continuous_conj.continuousAt.tendsto.comp (site_limit hs y)
  exact ((tendsto_const_nhds.sub (h2.const_mul u.val)).norm.log
    (norm_ne_zero_iff.mpr (neq_circle (y := y) hn))).const_mul _

end Arbitrary

end Barrier

end Chart
end DiskDet.Sobolev

