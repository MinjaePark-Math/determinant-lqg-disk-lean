import DiskDet.UniformExpansion

/-! # The unweighted expansion and the disk weighting law from the local heat estimate -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral


open scoped RealInnerProductSpace

theorem one_regular : ContDiff ℝ ∞ (fun _ : ℂ => (1:ℝ)) := contDiff_const

theorem direction_one (u : H0) : (direction one_regular).op u = u := by
  have h : (fun x => (direction one_regular).op x) = id := by
    apply dense_into.equalizer (by fun_prop) continuous_id
    funext v
    simp only [Function.comp_apply,Multiplier.op_into,id_eq]
    apply congrArg into
    apply Subtype.ext
    funext z
    exact one_mul _
  exact congrFun h u

theorem insertion_one (i : ℕ) : heatWeight one_regular 0 i = 1 := by
  unfold heatWeight System.diagonal
  rw [direction_one,real_inner_self_eq_norm_sq,(system (ray one_regular 0)).basis.orthonormal.1,
    one_pow]

theorem heat_congr {f g : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (e : f = g) : (system hf).heatC = (system hg).heatC := by
  subst g
  rfl

theorem inserted_flat (t : ℝ) : insertedHeat one_regular 0 t = (system flat).heatC t := by
  rw [← heat_congr (ray one_regular 0) flat (by ext; simp)]
  simp only [insertedHeat,insertion_one,Complex.ofReal_one,one_mul,System.heatC,System.heat,
    Complex.ofReal_tsum]

theorem SmoothHeat.flat_expansion (h : SmoothHeat) : FlatHeat := by
  obtain ⟨P,_,⟨K,hK⟩,_⟩ := h _ one_regular
  refine ⟨P 0,isBigO_iff.mpr ⟨K,?_⟩⟩
  filter_upwards [hK] with t ht
  simpa only [System.remainder,neg_neg,inserted_flat] using ht 0 ⟨le_rfl,zero_le_one⟩

theorem SmoothHeat.anomaly (h : SmoothHeat) :
    ∃ d : (ℂ → ℝ) → ℝ, IsSpectralRatio d ∧ PolyakovAlvarez d :=
  from_heat h.flat_expansion h.path

theorem SmoothHeat.disk (h : SmoothHeat) (B : SmoothBasis) :
    ∃ det : (ℂ → ℝ) → ℝ, IsSpectralRatio det ∧
      ∀ p q b d : ℝ, 0 < p → 0 < q → 0 < b → 0 < d →
        Conclusions B q d
          (fun n m => (diskLaw B p b).withDensity (diskWeight B det p q b d n m))
          (fun n m => cutoffCentered B n m p q b d) := by
  obtain ⟨det,hd,ha⟩ := h.anomaly
  exact ⟨det,hd,fun _ _ _ _ hp hq hb hd' => disk_weighting B ha hp hq hb hd'⟩

end DiskDet.Sobolev.Spectral

