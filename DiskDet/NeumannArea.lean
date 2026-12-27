import DiskDet.NeumannLaw
/-! # Area representatives of the Neumann completion

The bulk part maps to area L² by Poincaré. Only the harmonic block
needs square summability of the images of its orthonormal basis.
-/
open MeasureTheory Complex Set Metric InnerProductSpace
open scoped RealInnerProductSpace ComplexConjugate ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 750000
noncomputable section
namespace DiskDet.Sobolev.Neumann
open HarmonicMass

private theorem harmonic_synthesis (B : SmoothBasis) :
    ∃ T : Energy →L[ℝ] Plain, (∀ i, T (basis B (.inl i)) = 0) ∧
      (∀ j, T (basis B (.inr j)) = planeMode j) := by
  let v : ℕ ⊕ ℕ → Plain := Sum.elim (fun _ => 0) planeMode
  have hs : Summable (fun j => ‖v j‖ ^ 2) := by
    apply Summable.sum
    · simpa [Function.comp_def,v] using (summable_zero : Summable (fun _ : ℕ => (0 : ℝ)))
    · exact plane_summable
  obtain ⟨T,hT⟩ := exists_synthesis (basis B) v hs
  exact ⟨T, fun i => hT (.inl i), fun j => hT (.inr j)⟩

theorem adjoint_bulk (u : H0) : bulkEmb.adjoint (bulkEmb u) = u := by
  apply ext_inner_left ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem adjoint_mode (j : ℕ) : bulkEmb.adjoint (modeEmb j) = 0 := by
  apply ext_inner_left ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [inner_zero_right]
  exact mode_bulk j u

theorem area_exists :
    ∃ T : Energy →L[ℝ] Plain, (∀ u, T (bulkEmb u) = toL2 u) ∧
      (∀ j, T (modeEmb j) = planeMode j) := by
  obtain ⟨B⟩ := has_smooth_basis
  obtain ⟨A, hl, hr⟩ := harmonic_synthesis B
  have h0 : A.comp bulkEmb = 0 := by
    have hd : Dense ((Submodule.span ℝ (range (into ∘ B.e))) : Set H0) := by
      intro v
      change v ∈ (Submodule.span ℝ (range (into ∘ B.e))).topologicalClosure
      rw [B.total]
      exact Submodule.mem_top
    apply ContinuousLinearMap.ext_on hd
    rintro _ ⟨i,rfl⟩
    simpa only [basis_inl] using hl i
  refine ⟨toL2.comp bulkEmb.adjoint + A, ?_, ?_⟩
  · intro u
    have hu : A (bulkEmb u) = 0 := DFunLike.congr_fun h0 u
    simp [adjoint_bulk,hu]
  · intro j
    have hj : A (modeEmb j) = planeMode j := by rw [← basis_inr B,hr]
    simp [adjoint_mode,hj]

def area : Energy →L[ℝ] Plain := area_exists.choose

theorem area_bulk (u : H0) : area (bulkEmb u) = toL2 u := area_exists.choose_spec.1 u
theorem area_mode (j : ℕ) : area (modeEmb j) = planeMode j := area_exists.choose_spec.2 j

theorem observe_area : observe.comp area = observation := by
  apply Pinned.unique _ observation_pinned
  exact ⟨fun u => by simp [area_bulk], fun j => by simp [area_mode, harmonicImage]⟩

/-- Continuous linear maps out of the energy space agree once they agree
on compact gradients and the harmonic modes. -/
theorem total_maps {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A C : Energy →L[ℝ] F}
    (ht : ∀ t : Test, A (bulkEmb (into t)) = C (bulkEmb (into t)))
    (hm : ∀ j, A (modeEmb j) = C (modeEmb j)) : A = C := by
  obtain ⟨B⟩ := has_smooth_basis
  have h (i) : A (basis B i) = C (basis B i) := by
    cases i with
    | inl i => rw [basis_inl,ht]
    | inr j => rw [basis_inr,hm]
  apply ContinuousLinearMap.ext
  intro x
  have ha := ((basis B).hasSum_repr x).mapL A
  have hc := ((basis B).hasSum_repr x).mapL C
  simp only [map_smul,h] at ha
  simp only [map_smul] at hc
  exact ha.unique hc

end DiskDet.Sobolev.Neumann
