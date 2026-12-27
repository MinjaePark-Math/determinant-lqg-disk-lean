import DiskDet.Quenched

/-! Proposition 3.5. Rotate two independent GFF series and prove the equality
of Hilbert-valued laws. The coordinate argument is adapted from the earlier
disk project's LoopComparison module. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
namespace DiskDet.Rotation
noncomputable section
abbrev Coefficients := ℕ → ℝ
local notation "γ" => Loops.coordinateLaw 1

/-- In a sample (auxiliary field, independent field) the coefficient of the
independent field is a and the coefficient of the auxiliary field is s. -/
def mixture (a s : ℝ) (z : Coefficients × Coefficients) : Coefficients :=
  fun i => a * z.2 i + s * z.1 i

private theorem measurable_mixture (a s : ℝ) : Measurable (mixture a s) := by
  unfold mixture
  fun_prop

private theorem scalar_mixture {a s : ℝ} (h : a^2 + s^2 = 1) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun z => a * z.2 + s * z.1) =
      gaussianReal 0 1 := by
  let f := fun z : ℝ × ℝ => z.1 + z.2
  let g := fun x : ℝ => s * x
  let k := fun x : ℝ => a * x
  have hg : Measurable g := measurable_const.mul measurable_id
  have hk : Measurable k := measurable_const.mul measurable_id
  have hf : Measurable f := measurable_fst.add measurable_snd
  have eqf : (fun z : ℝ × ℝ => a * z.2 + s * z.1) = f ∘ Prod.map g k := by
    funext z
    exact add_comm _ _
  rw [eqf, ← Measure.map_map hf (hg.prodMap hk), ← Measure.map_prod_map _ _ hg hk]
  change Measure.conv ((gaussianReal 0 1).map (s * ·)) ((gaussianReal 0 1).map (a * ·)) = _
  rw [gaussianReal_map_const_mul, gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal]
  simp only [mul_zero, add_zero, mul_one]
  congr 1
  exact NNReal.eq (by simpa only [add_comm] using h)

/-- The unrestricted mixed field has exactly the reference marginal on its
entire infinite coefficient sequence, including the critical endpoint. -/
theorem mixture_standard_law {a s : ℝ} (h : a^2 + s^2 = 1) :
    ((γ).prod γ).map (mixture a s) = γ := by
  apply IsProjectiveLimit.unique _ (Measure.isProjectiveLimit_infinitePi _)
  intro t
  let mix := fun z : (t → ℝ) × (t → ℝ) => fun i => a * z.2 i + s * z.1 i
  have hmix : Measurable mix := by unfold mix; fun_prop
  have hr := Finset.measurable_restrict (X := fun _ : ℕ => ℝ) t
  rw [Measure.map_map hr (measurable_mixture a s)]
  change Measure.map (mix ∘ Prod.map t.restrict t.restrict) ((γ).prod γ) = _
  rw [← Measure.map_map hmix (hr.prodMap hr), ← Measure.map_prod_map _ _ hr hr]
  unfold Loops.coordinateLaw
  rw [Measure.infinitePi_map_restrict]
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ t
  have he := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ t
    (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 1)).map_eq
  rw [← he, Measure.map_map hmix e.measurable]
  change Measure.map (fun (z : t → ℝ × ℝ) i => a * (z i).2 + s * (z i).1) _ = _
  rw [Measure.pi_map_pi (f := fun _ => fun z : ℝ × ℝ => a * z.2 + s * z.1) (fun _ => by fun_prop)]
  simp_rw [scalar_mixture h]


open Readout
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

theorem rotate_field (v : ℕ → E) (hv : Summable fun j => ‖v j‖^2)
    {a s : ℝ} (h : a^2+s^2 = 1) :
    ((γ).prod γ).map (fun z => a • field id v z.2 + s • field id v z.1) =
      (γ).map (field id v) := by
  conv_rhs => rw [← mixture_standard_law h]
  rw [Measure.map_map (measurable_field id v) (measurable_mixture a s)]
  apply Measure.map_congr
  have ht := Quenched.gaussian_partial_ae v hv
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht,
    Measure.quasiMeasurePreserving_snd.ae ht] with z h₁ h₂
  have hx : field id v z.1 = _ := h₁.limUnder_eq
  have hy : field id v z.2 = _ := h₂.limUnder_eq
  rw [hx, hy]
  symm
  apply Tendsto.limUnder_eq
  simpa only [partialSum, id_eq, mixture, add_smul, Finset.sum_add_distrib, mul_smul,
    Finset.smul_sum] using (h₂.const_smul a).add (h₁.const_smul s)

/-- The critical splitting coefficients used in the supercritical disk. -/
theorem supercritical_rotation (v : ℕ → E) (hv : Summable fun j => ‖v j‖^2)
    {q : ℝ} (hq : 0 < q) (hq' : q ≤ 2) :
    ((γ).prod γ).map (fun z => (q / 2) • field id v z.2 +
      (Real.sqrt (4-q^2) / 2) • field id v z.1) = (γ).map (field id v) := by
  apply rotate_field v hv
  rw [div_pow, div_pow, Real.sq_sqrt (by nlinarith)]
  ring

end
end DiskDet.Rotation
