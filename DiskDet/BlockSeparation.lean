import DiskDet.GaussianIncrement

/-! # Gaussian separation for finite head blocks -/
open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped ENNReal NNReal Topology RealInnerProductSpace symmDiff
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
noncomputable section
namespace DiskDet.GaussianDistance

variable {n : ℕ}

theorem ex_add (x y : ℝ) : ex (x+y) = ex x * ex y := by
  rw [ex, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rfl

/-- No convexity of either set is needed. -/
theorem finite_separation {A B : Set (Fin n → ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {R b : ℝ} (hb : 0 ≤ b)
    (hab : ∀ x ∈ A, ∀ y ∈ B, R ≤ dist (pack y) (pack x)) :
    block n A * block n B ≤ ex ((b*len)^2 / 2 - b*R) := by
  rcases A.eq_empty_or_nonempty with h | h
  · simp [h]
  let f (x : Vec n) := infDist x (pack '' A)
  have hf : LipschitzWith 1 f := lipschitz_infDist_pt _
  have hm : Measurable (fun w : Vec n × Vec n => ex (b * (f w.2 - f w.1))) :=
    ex_meas.comp (measurable_const.mul ((hf.continuous.measurable.comp measurable_snd).sub
      (hf.continuous.measurable.comp measurable_fst)))
  have hlow : block n A * block n B * ex (b*R) ≤ ex ((b*len)^2/2) := by
    refine le_trans ?_ (increment_exp b hf)
    rw [← ((packed n).prod (packed n)).lintegral_comp hm,← Measure.prod_prod,mul_comm,
      ← setLIntegral_const]
    apply le_trans _ (setLIntegral_le_lintegral (A ×ˢ B) _)
    apply setLIntegral_mono' (hA.prod hB)
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change ex (b*R) ≤ ex (b * (f (pack y) - f (pack x)))
    have hz : f (pack x) = 0 := infDist_zero_of_mem (mem_image_of_mem _ hx)
    rw [hz,sub_zero]
    apply ex_mono
    apply mul_le_mul_of_nonneg_left _ hb
    apply (le_infDist (h.image pack)).mpr
    rintro _ ⟨u,hu,rfl⟩
    exact hab u hu y hy
  apply (ENNReal.mul_le_mul_right (c := ex (b*R))
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).mp
  rw [← ex_add,sub_add_cancel]
  exact hlow

end DiskDet.GaussianDistance

