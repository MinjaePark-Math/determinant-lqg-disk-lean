import DiskDet.StripConvergence

/-! A common drift coupling on the bands. A band carries the restriction
of the lateral length, so its time coordinate and path can be extended
continuously off the band by stopping at its endpoints. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Strip
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

open Sobolev ModeChange MobiusChart CriticalLocalization PerimeterDraw NearCritical
open UniformEmbedding SequenceLaw TwoCharge CriticalLength
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open scoped BoundedContinuousFunction
namespace Radius
variable {W : Type*} [MeasurableSpace W]

variable {S T : Type} [MeasurableSpace S] [MeasurableSpace T]

def drift (a : ℝ) := 2 / a - a / 2

theorem drift_zero : drift 2 = 0 := by norm_num [drift]

theorem drift_limit {c : ℕ → ℝ} (ht : Tendsto c atTop (𝓝 2)) :
    Tendsto (fun n => drift (c n)) atTop (𝓝 0) := by
  rw [← drift_zero]
  exact (tendsto_const_nhds.div ht (by norm_num)).sub (ht.div_const _)

def translate (m : ℝ) (z : Point) : Point := (z.1 + m,z.2)

theorem translated (v : ℝ≥0) (m : ℝ) :
    MeasurePreserving (translate m) (law 0 v) (law m v) := by
  have ht : MeasurePreserving (fun x => x + m) (gaussianReal 0 v) (gaussianReal m v) :=
    ⟨measurable_id.add_const m,by rw [gaussianReal_map_add_const,zero_add]⟩
  exact ht.prod (MeasurePreserving.id ((gaussianReal 0 v).prod (gaussianReal 0 v)))

structure Paths (T : Type) [MeasurableSpace T] where
  clock : ℕ → BoundaryPoint → ℝ≥0
  after : ∀ (k : ℕ) u, (k:ℝ≥0) ≤ clock k u
  continuous_time : ∀ k, Continuous (clock k)
  noise : ℕ → T × BoundaryPoint → Point
  measurable : ∀ k, Measurable (noise k)
  continuous : ∀ k t, Continuous (fun u => noise k (t,u))

structure Lateral (S : Type) [MeasurableSpace S] where
  part : ℕ → Kernel S BoundaryPoint
  sf : ∀ k, IsSFiniteKernel (part k)
  finite : ∀ k s, IsFiniteMeasure (part k s)

namespace Paths
variable (p : Paths T)

def Gaussian (Q : Measure T) : Prop :=
  ∀ k u, MeasurePreserving (fun t => p.noise k (t,u)) Q (law 0 (2 * p.clock k u))

def path (d : ℝ) (k : ℕ) (z : T × BoundaryPoint) :=
  translate (d * (p.clock k z.2 : ℝ)) (p.noise k z)

theorem path_meas (d : ℝ) (k : ℕ) : Measurable (p.path d k) :=
  ((p.measurable k).fst.add
    (measurable_const.mul (((p.continuous_time k).measurable.comp measurable_snd).coe_nnreal_real))).prodMk
      (p.measurable k).snd

def bands (l : Lateral S) (a : ℝ) : Bands S T BoundaryPoint where
  lateral := l.part
  sf := l.sf
  radial := p.path (drift a)
  meas := p.path_meas (drift a)

theorem estimate (l : Lateral S) (a : ℝ) {P : Measure S} {Q : Measure T}
    {M : ℝ≥0∞} (h : p.Gaussian Q)
    (hm : ∀ k, (∫⁻ s, l.part k s univ ^ (3/4:ℝ) ∂P) ≤ M) :
    (p.bands l a).Estimate P Q M := by
  refine ⟨fun k => ae_of_all _ fun s => ae_of_all _ fun u =>
    ⟨drift a * (p.clock k u : ℝ),2*p.clock k u,?_,?_⟩,hm⟩
  · exact_mod_cast mul_le_mul_of_nonneg_left (p.after k u) (by positivity : (0:ℝ≥0) ≤ 2)
  · exact (translated _ (drift a * (p.clock k u : ℝ))).comp (h k u)

def weighted (t : T) (k : ℕ) (f : BoundaryPoint →ᵇ ℝ≥0) :
    C((ℝ × ℝ) × BoundaryPoint, ℝ≥0) where
  toFun z := (Real.exp (-(z.1.1/2) * size (p.path z.1.2 k (t,z.2)))).toNNReal * f z.2
  continuous_toFun := by
    have ht := p.continuous_time k
    have hb := p.continuous k t
    have hw : Continuous (fun z : (ℝ × ℝ) × BoundaryPoint => p.path z.1.2 k (t,z.2)) :=
      ((hb.comp continuous_snd).fst.add
        (continuous_fst.snd.mul ((NNReal.continuous_coe.comp ht).comp continuous_snd))).prodMk
          (hb.comp continuous_snd).snd
    have hs : Continuous size := by unfold size; fun_prop
    exact (continuous_real_toNNReal.comp (Real.continuous_exp.comp
      ((continuous_fst.fst.div_const 2).neg.mul (hs.comp hw)))).mul
        (f.continuous.comp continuous_snd)

def test (a : ℝ) (t : T) (k : ℕ) (f : BoundaryPoint →ᵇ ℝ≥0) :=
  BoundedContinuousFunction.mkOfCompact ((p.weighted t k f).curry (a,drift a))

theorem test_limit {c : ℕ → ℝ} (ht : Tendsto c atTop (𝓝 2)) (t : T) (k : ℕ)
    (f : BoundaryPoint →ᵇ ℝ≥0) :
    Tendsto (fun n => p.test (c n) t k f) atTop (𝓝 (p.test 2 t k f)) := by
  have hg : Tendsto (fun n => (c n,drift (c n))) atTop (𝓝 (2,drift 2)) := by
    rw [drift_zero]
    exact ht.prodMk_nhds (drift_limit ht)
  exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
    (ContinuousMap.tendsto_iff_tendstoUniformly.mp
      (((p.weighted t k f).curry.continuous.tendsto _).comp hg))

end Paths
end Radius
end DiskDet.TripleAction.Strip
