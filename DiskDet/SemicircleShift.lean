import DiskDet.SemicircleRetained

/-! # Translation by a Gaussian vector in the closed span of the harmonic field -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped InnerProductSpace ENNReal NNReal
noncomputable section
namespace DiskDet.Semicircle
open HalfPlane
set_option maxHeartbeats 740000
set_option synthInstance.maxHeartbeats 110000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "H" => Lp ℝ 2 Pstd
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

variable {I : Type} {U : I → H} {Z : H}

def observations (U : I → H) (ω : ℕ → ℝ) (i : I) := U i ω
def response (U : I → H) (Z : H) (i : I) := ⟪U i,Z⟫_ℝ

theorem observations_meas (U : I → H) : Measurable (observations U) :=
  measurable_pi_lambda _ fun i => (Lp.stronglyMeasurable (U i)).measurable

theorem observations_sum (U : I → H) (c : I → ℝ) (s : Finset I) :
    (⇑(∑ i ∈ s, c i • U i)) =ᵐ[Pstd]
      fun ω => ∑ i ∈ s, c i * observations U ω i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lp.coeFn_zero ℝ 2 Pstd
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (c i • U i) (∑ j ∈ s, c j • U j),
      Lp.coeFn_smul (c i) (U i),ih] with ω ha hb hc
    rw [ha,Pi.add_apply,hb,Pi.smul_apply,smul_eq_mul,hc]
    rfl

theorem observations_linear [Fintype I] (hu : ∀ i, U i ∈ gaussianSpace)
    (L : (I → ℝ) →L[ℝ] ℝ) :
    ∃ V ∈ gaussianSpace, (⇑V) =ᵐ[Pstd] (fun ω => L (observations U ω)) ∧
      ∀ Z : H, ⟪V,Z⟫_ℝ = L (response U Z) := by
  classical
  let e := fun i : I => fun k : I => if i = k then (1 : ℝ) else 0
  let d := fun i => L (e i)
  have he (v : I → ℝ) : L v = ∑ i, d i * v i := by
    have hv : ∑ i, v i • e i = v := by
      funext k
      simp [Finset.sum_apply,e,mul_ite]
    have ht := congrArg L hv
    rw [map_sum] at ht
    simpa only [d,map_smul,smul_eq_mul,mul_comm] using ht.symm
  refine ⟨∑ i, d i • U i,gaussianSpace.sum_mem (fun i _ => gaussianSpace.smul_mem _ (hu i)),?_,?_⟩
  · simp_rw [he]
    exact observations_sum U d _
  · intro Z
    rw [he,sum_inner]
    simp only [real_inner_smul_left,response]

theorem observations_pair [Fintype I] (hu : ∀ i, U i ∈ gaussianSpace) (hz : Z ∈ gaussianSpace) :
    GaussianPair Pstd (observations U) (fun ω => -Z ω) (response U Z) (‖Z‖^2) := by
  intro L
  obtain ⟨V,hv,he,hc⟩ := observations_linear hu L
  refine ⟨‖V‖^2,fun t s => ⟨(‖t • V + (-s) • Z‖^2).toNNReal,?_,?_⟩⟩
  · refine Eq.trans ?_ (space_gaussian (gaussianSpace.add_mem
      (gaussianSpace.smul_mem t hv) (gaussianSpace.smul_mem (-s) hz)))
    apply Measure.map_congr
    filter_upwards [he,Lp.coeFn_add (t • V) ((-s) • Z),Lp.coeFn_smul t V,
      Lp.coeFn_smul (-s) Z] with ω h h₁ h₂ h₃
    rw [h₁,Pi.add_apply,h₂,h₃,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,h]
    ring
  · rw [Real.coe_toNNReal _ (sq_nonneg _),norm_add_sq_real,real_inner_smul_left,
      real_inner_smul_right,hc,norm_smul,norm_smul,mul_pow,mul_pow,
      Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
    ring

theorem observations_translate [Fintype I] (hu : ∀ i, U i ∈ gaussianSpace)
    (hz : Z ∈ gaussianSpace) (a : ℝ) :
    ((Pstd).withDensity (fun ω => ENNReal.ofReal (wickValue a Z ω))).map
      (fun ω => observations U ω - (a/2) • response U Z) = (Pstd).map (observations U) := by
  have h := cancel_shift (observations_pair hu hz) (observations_meas U)
    (Lp.stronglyMeasurable Z).measurable.neg (-(a/2))
  have he : tilt (-(a/2)) (‖Z‖^2) ∘ (fun ω => -Z ω) =
      fun ω => ENNReal.ofReal (wickValue a Z ω) := by
    funext ω
    simp only [Function.comp_apply,tilt,wickValue]
    congr 2
    ring
  simpa only [he,neg_smul,← sub_eq_add_neg] using h

end DiskDet.Semicircle
end
