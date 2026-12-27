import DiskDet.StripDrift

/-! Compact convergence is needed only for the lateral length.
The drift converges on the same continuous radial paths. -/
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

def Lateral.onBand (l : Lateral S) (k : ℕ) (s : S) : FiniteMeasure BoundaryPoint :=
  ⟨l.part k s,l.finite k s⟩

namespace Paths
variable (p : Paths T)

theorem piece_lt (l : Lateral S) {a : ℝ} (ha : 0 ≤ a) (k : ℕ) (x : S × T) :
    (p.bands l a).piece a k x univ < ∞ := by
  rw [Bands.piece_mass]
  refine lt_of_le_of_lt (b := ∫⁻ _ : BoundaryPoint, (1:ℝ≥0∞) ∂l.part k x.1)
    (lintegral_mono fun _ => factor_le_one ha _) ?_
  rw [lintegral_const,one_mul]
  exact (l.finite k x.1).measure_univ_lt_top

theorem head_lt (l : Lateral S) {a : ℝ} (ha : 0 ≤ a) (N : ℕ) (x : S × T) :
    (p.bands l a).head a N x univ < ∞ := by
  rw [Bands.head_apply]
  exact ENNReal.sum_lt_top.mpr fun k _ => p.piece_lt l ha k x

def part (l : Lateral S) (a : ℝ) (k : ℕ) (x : S × T) :=
  finite (clip ((p.bands l a).piece a k x))

theorem part_test (l : Lateral S) {a : ℝ} (ha : 0 ≤ a) (k : ℕ) (x : S × T)
    (f : BoundaryPoint →ᵇ ℝ≥0) :
    (p.part l a k x).testAgainstNN f = (l.onBand k x.1).testAgainstNN (p.test a x.2 k f) := by
  have hm : Measurable (fun u => (p.bands l a).density a k (x.2,u)) :=
    ((p.bands l a).density_meas a k).comp measurable_prodMk_left
  rw [← ENNReal.coe_inj,FiniteMeasure.testAgainstNN_coe_eq,FiniteMeasure.testAgainstNN_coe_eq,
    part,clip_spec (p.piece_lt l ha k x),Bands.piece,
    lintegral_withDensity_eq_lintegral_mul _ hm f.continuous.measurable.coe_nnreal_ennreal]
  refine lintegral_congr fun u => ?_
  have he : p.test a x.2 k f u = ((Real.exp (-(a/2) * size (p.path (drift a) k (x.2,u)))).toNNReal *
    f u : ℝ≥0) := rfl
  rw [he,ENNReal.coe_mul]
  rfl

theorem window_succ (l : Lateral S) {a : ℝ} (ha : 0 ≤ a) (k : ℕ) (x : S × T) :
    finite ((p.bands l a).window a (k+1) x) =
      finite ((p.bands l a).window a k x) + p.part l a k x := by
  apply FiniteMeasure.toMeasure_injective
  rw [FiniteMeasure.toMeasure_add,Bands.window,Bands.window,part,
    clip_spec (p.head_lt l ha _ x),clip_spec (p.head_lt l ha _ x),
    clip_spec (p.piece_lt l ha _ x)]
  exact Finset.sum_range_succ _ _

variable {P : Measure S} {Q : Measure T} [IsProbabilityMeasure Q]
    {L : ℕ → Lateral S} {l : Lateral S} {c : ℕ → ℝ}

theorem parts_converge (hc : ∀ n, 0 ≤ c n) (ht : Tendsto c atTop (𝓝 2))
    {k : ℕ} (hl : InProbability P (fun n => (L n).onBand k) (l.onBand k)) :
    InProbability (P.prod Q) (fun n => p.part (L n) (c n) k) (p.part l 2 k) := by
  intro u hu
  obtain ⟨v,hv,hv'⟩ := hl u hu
  have hm : MeasurePreserving Prod.fst (P.prod Q) P := measurePreserving_fst
  refine ⟨v,hv,?_⟩
  filter_upwards [hm.quasiMeasurePreserving.ae hv'] with x hx
  apply FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mpr
  intro f
  simp only [p.part_test _ (hc _) _ _,p.part_test _ (by norm_num : (0:ℝ) ≤ 2) _ _]
  exact varying_test hx ((p.test_limit ht x.2 k f).comp (hu.comp hv).tendsto_atTop)

theorem windows_converge (hc : ∀ n, 0 ≤ c n) (ht : Tendsto c atTop (𝓝 2))
    (hl : ∀ k, InProbability P (fun n => (L n).onBand k) (l.onBand k)) (N : ℕ) :
    InProbability (P.prod Q) (fun n => (p.bands (L n) (c n)).window (c n) N)
      ((p.bands l 2).window 2 N) := by
  induction N with
  | zero =>
    intro u _
    refine ⟨id,strictMono_id,ae_of_all _ fun x => ?_⟩
    simp only [Bands.window,Bands.head,Finset.range_zero,Finset.sum_empty]
    exact tendsto_const_nhds
  | succ k ih =>
    intro u hu
    obtain ⟨v,hv,hv'⟩ := ih u hu
    obtain ⟨w,hw,hw'⟩ := p.parts_converge (Q := Q) hc ht (hl k) (u ∘ v) (hu.comp hv)
    refine ⟨v ∘ w,hv.comp hw,?_⟩
    filter_upwards [hv',hw'] with x hx hy
    change Tendsto (fun n => finite ((p.bands (L (u (v (w n)))) (c (u (v (w n))))).window (c (u (v (w n)))) (k+1) x))
      atTop (𝓝 (finite ((p.bands l 2).window 2 (k+1) x)))
    simp only [p.window_succ _ (hc _) _ _,p.window_succ _ (by norm_num : (0:ℝ) ≤ 2) _ _]
    exact add_limit (hx.comp hw.tendsto_atTop) hy

end Paths
end Radius
end DiskDet.TripleAction.Strip
