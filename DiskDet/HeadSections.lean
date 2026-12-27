import DiskDet.GaussianBlocks

/-! # Disintegrating the standard normal sequence at a finite prefix -/
open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped ENNReal NNReal Topology RealInnerProductSpace symmDiff
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
noncomputable section
namespace DiskDet.GaussianDistance

open DiskDet.SequenceLaw

abbrev law := Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)

def fiber (n : ℕ) (A : Set (ℕ → ℝ)) (z : ℕ → ℝ) : Set (Fin n → ℝ) :=
  (fun x => joinBlocks (x,z)) ⁻¹' A

theorem fiber_meas (n : ℕ) {A : Set (ℕ → ℝ)} (hA : MeasurableSet A) (z : ℕ → ℝ) :
    MeasurableSet (fiber n A z) :=
  hA.preimage (measurable_join.comp (measurable_id.prodMk measurable_const))

theorem by_section (n : ℕ) {A : Set (ℕ → ℝ)} (hA : MeasurableSet A) :
    law A = ∫⁻ z, block n (fiber n A z) ∂law := by
  have he : ((block n).prod law).map joinBlocks = law :=
    join_law n (fun _ => gaussianReal 0 1)
  calc
    _ = ((block n).prod law) (joinBlocks ⁻¹' A) := by rw [← Measure.map_apply measurable_join hA,he]
    _ = _ := Measure.prod_apply_symm (hA.preimage measurable_join)

theorem join_fin {n : ℕ} (x : Fin n → ℝ) (z : ℕ → ℝ) (i : Fin n) :
    joinBlocks (x,z) i = x i := by
  simp only [joinBlocks,finSumNatEquiv_symm_apply_fin,Sum.elim_inl]

theorem fixed_section {C : Set (ℕ → ℝ)}
    (hC : C ∈ measurableCylinders (fun _ : ℕ => ℝ)) :
    ∃ n : ℕ, ∀ z, block (2*n) (fiber (2*n) C z) = law C := by
  have hm := (Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite law
    (isSetAlgebra_measurableCylinders (α := fun _ : ℕ => ℝ))
    generateFrom_measurableCylinders.symm).measurable _ hC
  obtain ⟨I,A,_,rfl⟩ := (mem_measurableCylinders C).mp hC
  let n := I.sup id + 1
  refine ⟨n,fun z => ?_⟩
  have he (w : ℕ → ℝ) :
      fiber (2*n) (cylinder I A) w = fiber (2*n) (cylinder I A) z := by
    ext x
    change (fun i : I => joinBlocks (x,w) i) ∈ A ↔ (fun i : I => joinBlocks (x,z) i) ∈ A
    have h (i : I) : i.val < 2*n := by
      have : i.val < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)
      omega
    have h' : (fun i : I => joinBlocks (x,w) i) = fun i : I => joinBlocks (x,z) i := by
      funext i
      change joinBlocks (x,w) (⟨i.val,h i⟩ : Fin (2*n)) =
        joinBlocks (x,z) (⟨i.val,h i⟩ : Fin (2*n))
      exact (join_fin x w ⟨_,h i⟩).trans (join_fin x z ⟨_,h i⟩).symm
    rw [h']
  rw [by_section (2*n) hm]
  simp_rw [he]
  simp

end DiskDet.GaussianDistance

