import DiskDet.NeumannBasis

/-! # Zero extension off the disk, including for energy limits. -/
open MeasureTheory Complex Set Metric InnerProductSpace
open scoped RealInnerProductSpace ComplexConjugate ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 750000
noncomputable section
namespace DiskDet.Sobolev.Neumann
open HarmonicMass

open Filter Topology

variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]

def diskOnly : Submodule ℝ (Lp F 2 (volume : Measure ℂ)) where
  carrier := {u | ∀ᵐ z ∂(volume : Measure ℂ), z ∉ D → u z = 0}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero F 2 (volume : Measure ℂ)] with z hz
    exact fun _ => hz
  add_mem' := by
    intro u v hu hv
    filter_upwards [hu,hv,Lp.coeFn_add u v] with z h k e
    intro hz
    rw [e,Pi.add_apply,h hz,k hz,add_zero]
  smul_mem' := by
    intro a u hu
    filter_upwards [hu,Lp.coeFn_smul a u] with z h e
    intro hz
    rw [e,Pi.smul_apply,h hz,smul_zero]

theorem diskOnly_closed : IsClosed (diskOnly F : Set (Lp F 2 (volume : Measure ℂ))) := by
  apply isClosed_of_closure_subset
  intro u hu
  obtain ⟨v,hv,hlim⟩ := mem_closure_iff_seq_limit.mp hu
  obtain ⟨s,_,hs⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hz : ∀ᵐ z ∂(volume : Measure ℂ), ∀ i, z ∉ D → v (s i) z = 0 :=
    ae_all_iff.mpr fun i => hv (s i)
  change ∀ᵐ z ∂(volume : Measure ℂ), z ∉ D → u z = 0
  filter_upwards [hz,hs] with z h k
  intro hD
  exact tendsto_nhds_unique k (tendsto_const_nhds.congr' (Eventually.of_forall
    fun i => (h i hD).symm))

theorem energy_support : energySpace ≤ diskOnly ℂ := by
  apply Submodule.topologicalClosure_minimal _ _ (diskOnly_closed ℂ)
  rw [Submodule.span_le]
  rintro g ⟨f,hf,rfl⟩
  change ∀ᵐ z ∂(volume : Measure ℂ), z ∉ D → diskGrad f hf z = 0
  filter_upwards [diskGrad_ae hf] with z h
  intro hz
  rw [h,indicator_of_notMem hz]

theorem plane_support (f : ℂ → ℝ) (hf : Continuous f) : plane f hf ∈ diskOnly ℝ := by
  change ∀ᵐ z ∂(volume : Measure ℂ), z ∉ D → plane f hf z = 0
  filter_upwards [plane_ae f hf] with z h
  intro hz
  rw [h,indicator_of_notMem hz]

theorem diskOnly_zero {u : Lp F 2 (volume : Measure ℂ)} (hu : u ∈ diskOnly F)
    (h : ∀ᵐ z ∂volume.restrict D, u z = 0) : u = 0 := by
  apply Lp.ext
  filter_upwards [hu,(ae_restrict_iff' measurableSet_ball).mp h,
    Lp.coeFn_zero F 2 (volume : Measure ℂ)] with z h₀ h₁ hz
  rw [hz]
  by_cases hD : z ∈ D
  · exact h₁ hD
  · exact h₀ hD

end DiskDet.Sobolev.Neumann
