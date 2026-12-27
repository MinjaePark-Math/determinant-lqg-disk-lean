import DiskDet.SemicircleTail

/-! # Full-circle convergence in mean for every continuous test -/
open MeasureTheory Real Filter Topology Set
open scoped ENNReal
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.Chart UniformEmbedding
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => FreeSample
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

local notation "M" => FiniteMeasure Boundary
variable (B : SmoothBasis) {a r : ℝ} {g : Boundary → ℝ} {v : ℕ → ℝ}

theorem local_squared (ha : a ∈ Ioo (0:ℝ) 2) (ha' : a^2 < 2)
    (hg : Continuous g) (hp : ∀ᶠ z in 𝓝 pole, g z = 0)
    (hv : ∀ n, 0 < v n) (ht : Tendsto v atTop (𝓝[>] 0)) :
    (∀ᶠ n in atTop, Integrable (fun ω => (evalTest g (wickCircle B a (v n)) ω -
      evalTest g (radialCircle ha) ω)^2) freeSource) ∧
    Tendsto (fun n => mse (evalTest g (wickCircle B a (v n))) (evalTest g (radialCircle ha)))
      atTop (𝓝 0) := by
  obtain ⟨R,hs,hR⟩ := ((eventually_local hp).and (eventually_ge_atTop (0:ℝ))).exists
  obtain ⟨hi,hl⟩ := full_mean_square B ha ha' hg hR hs hv ht
  have hz : MemLp (evalTest g (radialCircle ha)) 2 freeSource :=
    (circleTest_moment ha ha' hg hR hs).1.comp_measurePreserving
      (show MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd from measurePreserving_snd)
  constructor
  · filter_upwards [hi] with n hn
    have hx : MemLp (evalTest g (wickCircle B a (v n))) 2 freeSource :=
      hn.ae_eq (wickCircle_segment B (hv n) a hg hs).symm
    exact (hx.sub hz).integrable_sq
  apply hl.congr'
  filter_upwards with n
  apply integral_congr_ae
  filter_upwards [wickCircle_segment B (hv n) a hg hs] with ω h
  rw [evalTest,h]
  rfl

theorem mean_abs_of_square {X : ℕ → Ω → ℝ}
    (hi : ∀ᶠ n in atTop, Integrable (fun ω => (X n ω)^2) freeSource)
    (hl : Tendsto (fun n => ∫ ω, (X n ω)^2 ∂freeSource) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, |X n ω| ∂freeSource) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hi,hl.eventually (gt_mem_nhds (show (0:ℝ) < ε^2/4 by positivity))]
    with n hn he
  have h := (integrable_const (μ := freeSource) (ε/2)).add (hn.div_const (ε/2))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  apply lt_of_le_of_lt (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) h ?_)
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) (hn.div_const _),integral_const,
      Measure.real,measure_univ,ENNReal.toReal_one,one_smul,integral_div]
    have hlt : (∫ ω, (X n ω)^2 ∂freeSource) / (ε/2) < ε/2 :=
      (div_lt_iff₀ (by positivity : 0 < ε/2)).mpr (by linarith)
    linarith
  filter_upwards with ω
  change |X n ω| ≤ ε/2 + (X n ω)^2 / (ε/2)
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity : 0 < ε/2)]
  nlinarith [sq_abs (X n ω),sq_nonneg (|X n ω| - ε/4)]

theorem local_mean (ha : a ∈ Ioo (0:ℝ) 2) (ha' : a^2 < 2)
    (hg : Continuous g) (hp : ∀ᶠ z in 𝓝 pole, g z = 0)
    (hv : ∀ n, 0 < v n) (ht : Tendsto v atTop (𝓝[>] 0)) :
    Tendsto (fun n => ∫ ω, |evalTest g (wickCircle B a (v n)) ω -
      evalTest g (radialCircle ha) ω| ∂freeSource) atTop (𝓝 0) := by
  obtain ⟨hi,hl⟩ := local_squared B ha ha' hg hp hv ht
  exact mean_abs_of_square (X := fun n ω => evalTest g (wickCircle B a (v n)) ω -
    evalTest g (radialCircle ha) ω) hi hl

theorem cut_error (ha : a ∈ Ioo (0:ℝ) 2) (hr : 0 < r)
    (hg : Continuous g) {f : Boundary → ℝ} (hf : Continuous f) :
    (∫ ω, |evalTest g (wickCircle B a r) ω - evalTest g (radialCircle ha) ω| ∂freeSource) ≤
    (∫ z, |g z - f z| ∂lineLaw.map edge) +
    (∫ ω, |evalTest f (wickCircle B a r) ω - evalTest f (radialCircle ha) ω| ∂freeSource) +
    (∫ z, |g z - f z| ∂arcLaw) := by
  have hm := wickCircle_meas B hr a
  have he := wickCircle_intensity B hr a
  have hm' := radialCircle_meas ha
  have he' := radialCircle_intensity ha
  have i := evalTest_integrable hm he hg
  have j := evalTest_integrable hm he hf
  have k := evalTest_integrable hm' he' hg
  have l := evalTest_integrable hm' he' hf
  apply le_trans _ (add_le_add (add_le_add_right (test_difference hm he hg hf) _)
    (test_difference hm' he' hg hf))
  have hij : Integrable (fun ω => |evalTest g (wickCircle B a r) ω -
      evalTest f (wickCircle B a r) ω|) freeSource := (i.sub j).abs
  have hjl : Integrable (fun ω => |evalTest f (wickCircle B a r) ω -
      evalTest f (radialCircle ha) ω|) freeSource := (j.sub l).abs
  have hkl : Integrable (fun ω => |evalTest g (radialCircle ha) ω -
      evalTest f (radialCircle ha) ω|) freeSource := (k.sub l).abs
  have hadd := integral_add (hij.add hjl) hkl
  simp only [Pi.add_apply] at hadd
  rw [← integral_add hij hjl,← hadd]
  apply integral_mono (i.sub k).abs (((i.sub j).abs.add (j.sub l).abs).add (k.sub l).abs)
  intro ω
  exact le_trans (abs_sub_le _ (evalTest f (radialCircle ha) ω) _)
    (add_le_add (abs_sub_le _ (evalTest f (wickCircle B a r) ω) _) (abs_sub_comm _ _).le)

/-- Convergence in mean, including the constant test and tests meeting the pole. -/
theorem full_circle_L1 (ha : a ∈ Ioo (0:ℝ) 2) (ha' : a^2 < 2)
    (hg : Continuous g) (hv : ∀ n, 0 < v n) (ht : Tendsto v atTop (𝓝[>] 0)) :
    Tendsto (fun n => ∫ ω, |evalTest g (wickCircle B a (v n)) ω -
      evalTest g (radialCircle ha) ω| ∂freeSource) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h := gt_mem_nhds (show (0:ℝ) < ε/3 by positivity)
  obtain ⟨k,hk,hk'⟩ := (((trim_limit hg line_avoids).eventually h).and
    ((trim_limit hg (Barrier.diffuse pole)).eventually h)).exists
  filter_upwards [(local_mean B ha ha' (trim_cont hg k) (trim_local g k) hv ht).eventually h]
    with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  exact (cut_error B ha (hv n) hg (trim_cont hg k)).trans_lt
    ((add_lt_add (add_lt_add hk hn) hk').trans_eq (by ring))

end DiskDet.Semicircle
end
