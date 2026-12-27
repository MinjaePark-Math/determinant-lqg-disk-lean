import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact
import DiskDet.SobolevInjection
import DiskDet.DiskTorus
import DiskDet.SobolevBasis
import DiskDet.SpectralRayleigh

/-! # An eigenvector on every nonzero closed invariant subspace -/
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace ENNReal NNReal
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 135000
noncomputable section
namespace DiskDet.Sobolev.Spectral

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} (hs : T.toLinearMap.IsSymmetric)
    (hp : ∀ x : H, x ≠ 0 → 0 < ⟪T x,x⟫) {V : Submodule ℝ H}
    (hi : ∀ x ∈ V, T x ∈ V)

include hp hs hi in
theorem approximate (hv : V ≠ ⊥) :
    ∃ c : ℝ, 0 < c ∧ ∃ u : ℕ → H, (∀ n, u n ∈ V) ∧ (∀ n, ‖u n‖ = 1) ∧
      Tendsto (fun n => T (u n) - c • u n) atTop (𝓝 0) := by
  obtain ⟨v,hv',hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv
  have hne' : (valuesOn T V).Nonempty :=
    ⟨_,_,V.smul_mem ‖v‖⁻¹ hv',normalize hne,rfl⟩
  let c := sSup (valuesOn T V)
  have hc := top_pos hp hv
  obtain ⟨r,_,hr,hmem⟩ := exists_seq_tendsto_sSup hne' (bounded T V)
  have hm (n) : ∃ v ∈ V, ‖v‖ = 1 ∧ ⟪T v,v⟫ = r n := hmem n
  choose u hu hn he using hm
  refine ⟨c,hc,u,hu,hn,tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  have hlim : Tendsto (fun n => 2*c^2 - 2*c*r n) atTop (𝓝 0) := by
    rw [show (0:ℝ) = 2*c^2 - 2*c*c by ring]
    exact tendsto_const_nhds.sub (tendsto_const_nhds.mul hr)
  have hlim' := Real.continuous_sqrt.continuousAt.tendsto.comp hlim
  rw [Real.sqrt_zero] at hlim'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim' (fun n => norm_nonneg _)
  intro n
  have hb := residual hs hp hi (hu n) (hn n) hc
  dsimp only at hb
  rw [he n] at hb
  exact (Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt hb)

include hp hs hi in
theorem eigenvector (hk : IsCompactOperator T) (hv : V ≠ ⊥) (hcl : IsClosed (V : Set H)) :
    ∃ (c : ℝ) (x : H), 0 < c ∧ x ∈ V ∧ x ≠ 0 ∧ T x = c • x := by
  obtain ⟨c,hc,u,hu,hn,hlim⟩ := approximate hs hp hi hv
  have hmem (n : ℕ) : T (u n) ∈ closure (T '' Metric.closedBall 0 1) :=
    subset_closure ⟨u n,by rw [Metric.mem_closedBall,dist_zero_right,hn],rfl⟩
  obtain ⟨x,_,s,hs',hx⟩ := (hk.isCompact_closure_image_closedBall 1).tendsto_subseq hmem
  have ht : Tendsto (fun i => c • u (s i)) atTop (𝓝 x) := by
    have h := hx.sub (hlim.comp hs'.tendsto_atTop)
    simpa only [Function.comp_def,sub_sub_cancel,sub_zero] using h
  have hnx : ‖x‖ = c := by
    have h := ht.norm
    simp only [norm_smul,hn,mul_one,Real.norm_eq_abs,abs_of_pos hc] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  refine ⟨c,x,hc,hcl.mem_of_tendsto ht (Eventually.of_forall fun i => V.smul_mem _ (hu _)),
    (norm_pos_iff.mp (hnx.symm ▸ hc)),?_⟩
  have he := (T.continuous.tendsto _).comp ht
  have he' := hx.const_smul c
  simp only [Function.comp_def,map_smul] at he he'
  exact tendsto_nhds_unique he he'

end DiskDet.Sobolev.Spectral

