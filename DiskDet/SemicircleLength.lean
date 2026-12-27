import DiskDet.SemicircleProducts
import DiskDet.SemicircleIdentification

/-! # Local full-field comparison in mean square

Both coordinates of the centered disk field are present. We compare
variance-normalized semicircle exponentials on the original product
space to the circle chaos already constructed from the second coordinate.
The tests are supported away from the Cayley pole. -/
open MeasureTheory Real Filter Topology Set
noncomputable section
namespace DiskDet.Semicircle
open Sobolev UniformEmbedding
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => FreeSample
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw;infer_instance
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

variable (B : SmoothBasis) {a R : ℝ} {f : ℝ → ℝ} {g : Boundary → ℝ} {u : ℕ → ℝ}

def mse (X Y : Ω → ℝ) := ∫ ω, (X ω - Y ω)^2 ∂freeSource

theorem mse_le {X Y Z : Ω → ℝ} (hx : MemLp X 2 freeSource)
    (hy : MemLp Y 2 freeSource) (hz : MemLp Z 2 freeSource) :
    mse X Z ≤ 2 * mse X Y + 2 * mse Y Z := by
  have hi : Integrable (fun ω => (X ω - Z ω)^2) freeSource :=
    (hx.sub hz).integrable_sq
  have hj : Integrable (fun ω => (X ω - Y ω)^2) freeSource :=
    (hx.sub hy).integrable_sq
  have hk : Integrable (fun ω => (Y ω - Z ω)^2) freeSource :=
    (hy.sub hz).integrable_sq
  unfold mse
  rw [← integral_const_mul,← integral_const_mul,← integral_add (hj.const_mul 2) (hk.const_mul 2)]
  refine integral_mono hi ((hj.const_mul 2).add (hk.const_mul 2)) ?_
  intro ω
  dsimp
  nlinarith [sq_nonneg (X ω - 2 * Y ω + Z ω)]

theorem small_error (hR : 0 ≤ R) (ha : a^2 < 2) (hf : Continuous f)
    (hp : ∀ n, 0 < u n) (ht : Tendsto u atTop (𝓝[>] 0)) :
    (∀ᶠ n in atTop, MemLp (tested R f (fullDensity B a (u n))) 2 freeSource ∧
      MemLp (tested R f (pureDensity a (u n))) 2 freeSource) ∧
    Tendsto (fun n => mse (tested R f (fullDensity B a (u n)))
      (tested R f (pureDensity a (u n)))) atTop (𝓝 0) := by
  have hi := fullPair_L1 hR ha hp hp ht ht
  have hj := harmonic_L1 hR ha ht ht hp hp
  have hl := (weighted_limit hf hi).sub (weighted_limit hf hj)
  rw [sub_self] at hl
  constructor
  · filter_upwards [hi.2.1,hj.2.1] with n hn hm
    have h := error_integral B (hp n) hf hn hm
    exact ⟨h.1,h.2.1⟩
  apply hl.congr'
  filter_upwards [hi.2.1,hj.2.1] with n hn hm
  exact (error_integral B (hp n) hf hn hm).2.2.symm

def circleSample (ha : a ∈ Ioo (0:ℝ) 2) (g : Boundary → ℝ) (ω : Ω) :=
  circleTest ha g ω.2

theorem pure_limit (ha : a ∈ Ioo (0:ℝ) 2) (ha' : a^2 < 2)
    (hg : Continuous g) (hR : 0 ≤ R) (hs : LocalTest g R)
    (ht : Tendsto u atTop (𝓝[>] 0)) :
    Tendsto (fun n => mse (tested R (pullTest g) (pureDensity a (u n)))
      (circleSample ha g)) atTop (𝓝 0) := by
  have hm : MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd :=
    measurePreserving_snd
  apply (semicircle_circle_mse ha ha' hg hR hs ht).congr'
  filter_upwards [small ht] with n hn
  let F := fun ω => ∫ x, pullTest g x * sampleDensity a (u n) (x,ω) ∂segment R
  have hi : MemLp F 2 Pstd := (Lp.memLp _).ae_eq
    (tested_semi a R (pullTest_cont hg) hn.1)
  have hj := (circleTest_moment ha ha' hg hR hs).1
  have h : AEStronglyMeasurable (fun ω => (F ω - circleTest ha g ω)^2)
      (freeSource.map (@Prod.snd (ℕ → ℝ) (ℕ → ℝ))) := by
    rw [hm.map_eq]
    exact (hi.sub hj).integrable_sq.1
  have he := integral_map hm.aemeasurable h
  rw [hm.map_eq] at he
  exact he

theorem full_mean_square (ha : a ∈ Ioo (0:ℝ) 2) (ha' : a^2 < 2)
    (hg : Continuous g) (hR : 0 ≤ R) (hs : LocalTest g R)
    (hp : ∀ n, 0 < u n) (ht : Tendsto u atTop (𝓝[>] 0)) :
    (∀ᶠ n in atTop, MemLp (tested R (pullTest g) (fullDensity B a (u n))) 2 freeSource) ∧
    Tendsto (fun n => mse (tested R (pullTest g) (fullDensity B a (u n)))
      (circleSample ha g)) atTop (𝓝 0) := by
  obtain ⟨hi,he⟩ := small_error B hR ha' (pullTest_cont hg) hp ht
  have hm : MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd :=
    measurePreserving_snd
  have hz : MemLp (circleSample ha g) 2 freeSource :=
    (circleTest_moment ha ha' hg hR hs).1.comp_measurePreserving hm
  have hl := (he.const_mul 2).add ((pure_limit ha ha' hg hR hs ht).const_mul 2)
  rw [mul_zero,add_zero] at hl
  refine ⟨hi.mono (fun n hn => hn.1),squeeze_zero' ?_ ?_ hl⟩
  · exact Eventually.of_forall fun n => integral_nonneg fun ω => sq_nonneg _
  filter_upwards [hi] with n hn
  exact mse_le hn.1 hn.2 hz

/-- Both the zero-boundary and harmonic components come from the original
Gaussian sequences in the centered disk construction. Normalization here
uses the exact variance at every point. -/
theorem full_local_circle_limit (ha : a ∈ Ioo (0:ℝ) 2) (ha' : a^2 < 2)
    (hg : Continuous g) (hp : ∀ᶠ z in 𝓝 pole, g z = 0) :
    ∀ᶠ R in atTop, ∀ v : ℕ → ℝ, Tendsto v atTop (𝓝[>] 0) →
      Tendsto (fun n => ∫ ω, ((∫ x, pullTest g x * fullDensity B a (v n) (x,ω) ∂segment R)
        - circleTest ha g ω.2)^2 ∂freeSource) atTop (𝓝 0) := by
  filter_upwards [eventually_local hp,eventually_ge_atTop (0:ℝ)] with R hr hR
  intro v ht
  let w := fun n => if 0 < v n then v n else 1
  have hw : w =ᶠ[atTop] v := by
    filter_upwards [small ht] with n hn
    exact if_pos hn.1
  have hw' (n : ℕ) : 0 < w n := by unfold w; split <;> positivity
  apply (full_mean_square B ha ha' hg hR hr hw' (ht.congr' hw.symm)).2.congr'
  filter_upwards [hw] with n hn
  rw [hn]
  rfl

end DiskDet.Semicircle
end
