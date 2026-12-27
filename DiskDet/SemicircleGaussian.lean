import DiskDet.SemicircleHarmonic

/-! # Gaussianity of harmonic semicircle averages

Work in the closed linear span of the interior point variables in L².
The characteristic functions pass to that closure, which also contains
the angular integrals. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped InnerProductSpace NNReal
noncomputable section
namespace DiskDet.Semicircle
open HarmonicMass
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "H" => Lp ℝ 2 Pstd
local notation "D₀" => {z : ℂ // ‖z‖ < 1}
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw;infer_instance

def points : D₀ → H := fun z => pointL2 z.val

def finiteSpan := Submodule.span ℝ (range points)
def gaussianSpace := finiteSpan.topologicalClosure

theorem point_mem {z : ℂ} (hz : ‖z‖ < 1) : pointL2 z ∈ finiteSpan :=
  Submodule.subset_span (Set.mem_range_self (f := points) (⟨z,hz⟩ : D₀))

theorem mean_mem (x : ℝ) {s : ℝ} (hs : 0 < s) : meanVector x s ∈ gaussianSpace := by
  rw [gaussianSpace,← Submodule.orthogonal_orthogonal_eq_closure]
  apply Submodule.smul_mem
  rw [Submodule.mem_orthogonal]
  intro v hv
  have he : ⟪v, ∫ θ in Ioo 0 Real.pi, arcVector x s θ⟫_ℝ =
      ∫ θ in Ioo 0 Real.pi, ⟪v,arcVector x s θ⟫_ℝ :=
    ((innerSL ℝ v).integral_comp_comm (arcVector_integrable x hs)).symm
  rw [he]
  refine Eq.trans ?_ (integral_zero (α := ℝ) (G := ℝ) (μ := volume.restrict (Ioo 0 Real.pi)))
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal _ _).mp hv _ (point_mem (chart_lt (arch_pos x hs hθ)))

theorem sum_ae (s : Finset D₀) (c : D₀ → ℝ) :
    (⇑(∑ z ∈ s, c z • points z)) =ᵐ[Pstd]
      fun ω => ∑ z ∈ s, c z * field ω z.val := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lp.coeFn_zero ℝ 2 Pstd
  | @insert z s hz ih =>
    simp only [Finset.sum_insert hz]
    filter_upwards [Lp.coeFn_add (c z • points z) (∑ w ∈ s, c w • points w),
      Lp.coeFn_smul (c z) (points z),field_ae_pointL2 z.property,ih] with ω ha hb hc hd
    rw [ha,Pi.add_apply,hb,Pi.smul_apply,smul_eq_mul,hd,hc]
    rfl

theorem sum_norm (s : Finset D₀) (c : D₀ → ℝ) :
    ‖∑ z ∈ s, c z • points z‖^2 = ∑ z ∈ s, ∑ w ∈ s,
      c z * c w * HarmonicKernel.K z.val w.val := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [real_inner_smul_left,real_inner_smul_right,points,points,
    pointL2_inner z.property w.property,mul_assoc]

theorem finite_gaussian {X : H} (h : X ∈ finiteSpan) :
    (Pstd).map X = gaussianReal 0 (‖X‖^2).toNNReal := by
  obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  simp only [Finsupp.sum]
  rw [Measure.map_congr (sum_ae c.support c),sum_norm]
  exact field_linear_gaussian c.support c Subtype.val (fun i _ => i.property)

theorem space_gaussian {X : H} (h : X ∈ gaussianSpace) :
    (Pstd).map X = gaussianReal 0 (‖X‖^2).toNNReal := by
  change X ∈ (finiteSpan.topologicalClosure : Set H) at h
  rw [Submodule.topologicalClosure_coe] at h
  obtain ⟨Y,hY,hl⟩ := mem_closure_iff_seq_limit.mp h
  obtain ⟨k,hk,he⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  apply Measure.ext_of_charFun
  funext t
  let T := BoundedContinuousFunction.innerProbChar t
  have lim : Tendsto (fun n => charFun ((Pstd).map (Y (k n))) t)
      atTop (𝓝 (charFun ((Pstd).map X) t)) := by
    have e (Z : H) : charFun ((Pstd).map Z) t = ∫ ω, T (Z ω) ∂Pstd := by
      rw [charFun_eq_integral_innerProbChar, integral_map (Lp.memLp Z).aemeasurable
        T.continuous.aestronglyMeasurable]
    simp_rw [e]
    apply tendsto_integral_filter_of_norm_le_const
    · exact Eventually.of_forall fun n =>
        T.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
    · exact ⟨‖T‖,Eventually.of_forall fun n => ae_of_all _ fun ω => T.norm_coe_le_norm _⟩
    · filter_upwards [he] with ω hω
      exact T.continuous.continuousAt.tendsto.comp hω
  refine tendsto_nhds_unique lim ?_
  simp_rw [fun n => finite_gaussian (hY (k n)),charFun_gaussianReal,
    Real.coe_toNNReal _ (sq_nonneg _)]
  have hc : Continuous (fun a : ℝ => Complex.exp ((t:ℂ) * (↑(0:ℝ)) * Complex.I -
      (a:ℂ) * (t:ℂ)^2 / 2)) := by fun_prop
  exact hc.continuousAt.tendsto.comp ((hl.comp hk.tendsto_atTop).norm.pow 2)



theorem point_space {z : ℂ} (hz : ‖z‖ < 1) : pointL2 z ∈ gaussianSpace :=
  finiteSpan.le_topologicalClosure (point_mem hz)

theorem mean_gaussian (x : ℝ) {s : ℝ} (hs : 0 < s) :
    (Pstd).map (meanVector x s) = gaussianReal 0 (‖meanVector x s‖^2).toNNReal :=
  space_gaussian (mean_mem x hs)

theorem linear_gaussian {ι : Type*} (S : Finset ι) (c : ι → ℝ) (V : ι → H)
    (hv : ∀ i ∈ S, V i ∈ gaussianSpace) :
    (Pstd).map (⇑(∑ i ∈ S, c i • V i)) =
      gaussianReal 0 (‖∑ i ∈ S, c i • V i‖^2).toNNReal :=
  space_gaussian (gaussianSpace.sum_mem (fun i hi => gaussianSpace.smul_mem _ (hv i hi)))

def wickValue (a : ℝ) (X : H) (ω : ℕ → ℝ) := Real.exp (a/2 * X ω - a^2/8 * ‖X‖^2)

theorem wick_mean {X : H} (hx : X ∈ gaussianSpace) (a : ℝ) :
    (∫ ω, wickValue a X ω ∂Pstd) = 1 := by
  simp only [wickValue,Real.exp_sub,integral_div]
  change mgf (⇑X) Pstd (a/2) / _ = _
  rw [mgf_gaussianReal (space_gaussian hx), Real.coe_toNNReal _ (sq_nonneg _),
    show 0 * (a/2) + ‖X‖^2 * (a/2)^2 / 2 = a^2/8 * ‖X‖^2 by ring]
  exact div_self (Real.exp_ne_zero _)

theorem wick_integrable {X : H} (hx : X ∈ gaussianSpace) (a : ℝ) :
    Integrable (wickValue a X) Pstd :=
  .of_integral_ne_zero (by rw [wick_mean hx];norm_num)

theorem wick_product (a : ℝ) (X Y : H) :
    (fun ω => wickValue a X ω * wickValue a Y ω) =ᵐ[Pstd]
    fun ω => wickValue a (X+Y) ω * Real.exp (a^2 / 4 * ⟪X,Y⟫_ℝ) := by
  filter_upwards [Lp.coeFn_add X Y] with ω hω
  simp only [wickValue,hω,Pi.add_apply,← Real.exp_add,norm_add_sq_real]
  congr 1
  ring

theorem wick_pair {X Y : H} (hx : X ∈ gaussianSpace) (hy : Y ∈ gaussianSpace) (a : ℝ) :
    (∫ ω, wickValue a X ω * wickValue a Y ω ∂Pstd) =
      Real.exp (a^2/4 * ⟪X,Y⟫_ℝ) := by
  rw [integral_congr_ae (wick_product a X Y),integral_mul_const,
    wick_mean (gaussianSpace.add_mem hx hy),one_mul]

theorem mixed_moment (a x y : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (ht' : t < 1) :
    (∫ ω, wickValue a (meanVector x s) ω * wickValue a (pointL2 (t * chart y)) ω ∂Pstd) =
      Real.exp (a^2/4 * mixed x s y t) := by
  rw [wick_pair (mean_mem x hs) (point_space (by rwa [radial_norm y ht])),
    meanVector_pair x y hs ht ht']

end DiskDet.Semicircle
end
