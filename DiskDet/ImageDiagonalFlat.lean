import DiskDet.InitialRowLimit

/-! ## InitialRowTests -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {T s t K : ℝ}

variable {σ q : ℂ → ℝ} (hc : ContinuousOn σ (closedBall 0 1))
variable (hq : ContinuousOn q (closedBall 0 1))

theorem initial_read (u : Plain) (f : Test) :
    ⟪u,values f⟫_ℝ = ∫ z, f.val z • u z := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [values_ae f] with z h
  rw [h,RCLike.inner_apply',smul_eq_mul]
  simp [mul_comm]

theorem initial_unique {u v : Plain} (hu : u ∈ diskSpace hc) (hv : v ∈ diskSpace hc)
    (he : ∀ f : Test, ⟪u,values f⟫_ℝ = ⟪v,values f⟫_ℝ) : u = v := by
  have hi : ∀ᵐ z ∂volume, z ∈ D → (u-v) z = 0 := by
    apply isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((Lp.memLp (u-v)).locallyIntegrable (by norm_num)).locallyIntegrableOn D)
    intro f hf _ hs
    rw [← initial_read (u-v) ⟨f,hf,hs⟩,inner_sub_left,he,sub_self]
  have hp := (perp_disk hc _).mpr hi
  exact sub_eq_zero.mp (inner_self_eq_zero.mp
    (Submodule.inner_right_of_mem_orthogonal ((diskSpace hc).sub_mem hu hv) hp))

theorem initial_probe (i : ℕ) : probeMode hc hq i ∈ diskSpace hc := by
  apply (disk_support hc _).mpr
  filter_upwards [probeMode_ae hc hq i,(disk_support hc _).mp (area_mem hc i)] with z h he hz
  rw [h,he hz,mul_zero]

theorem initial_probe_test (i : ℕ) (f : Test) :
    ⟪probeMode hc hq i,values f⟫_ℝ = ∫ z in D, q z * f.val z * areaMode hc i z := by
  rw [← plane_values,inner_plane_integral]
  apply setIntegral_congr_ae measurableSet_ball
  filter_upwards [probeMode_ae hc hq i] with z h hz
  rw [h,diskProbe,indicator_of_mem (ball_subset_closedBall hz)]
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## InitialRowSwap -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {T s t K : ℝ}

variable {σ q : ℂ → ℝ} (hc : ContinuousOn σ (closedBall 0 1))
variable (hq : ContinuousOn q (closedBall 0 1))

variable {F : ℂ → ℂ → ℝ} (hf : Continuous (Function.uncurry F))

def initialAction (F : ℂ → ℂ → ℝ) (f : ℂ → ℝ) (x : ℂ) := ∫ y in D, f y * F y x

include hf in
theorem initial_cont {f : ℂ → ℝ} (h : Continuous f) : Continuous (initialAction F f) :=
  integral_column_cont (F := fun x y => f y * F y x)
    ((h.comp continuous_snd).mul (hf.comp continuous_swap)) measurableSet_ball (Subset.refl _)

include hf in
theorem initial_integrable (v : Plain) {f : ℂ → ℝ} (h : Continuous f) :
    Integrable (fun p : ℂ × ℂ => f p.1 * F p.1 p.2 * v p.2)
      ((volume.restrict D).prod (volume.restrict D)) := by
  have ha : Continuous (fun p : ℂ × ℂ => f p.1 * F p.1 p.2) := (h.comp continuous_fst).mul hf
  have hk := isCompact_closedBall (0:ℂ) 1
  obtain ⟨C,hC⟩ := (hk.prod hk).exists_bound_of_continuousOn ha.continuousOn
  haveI : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  apply ((disk_int_lp (Subset.refl D) v).comp_snd (volume.restrict D)).bdd_mul'
    (c := C) ha.aestronglyMeasurable
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_ball.prod measurableSet_ball)] with p hp
  exact hC p ⟨ball_subset_closedBall hp.1,ball_subset_closedBall hp.2⟩

theorem initial_swap (i : ℕ) (f : Test) :
    ⟪kernelRow hc hf i,values f⟫_ℝ =
      ∫ x in D, initialAction F f.val x * areaMode hc i x := by
  rw [← plane_values,kernelRow,plane_inner]
  have h := integral_integral_swap (f := fun y x => f.val y * F y x * areaMode hc i x)
    (initial_integrable hf (areaMode hc i) (smooth f).continuous)
  refine Eq.trans ?_ (h.trans ?_)
  · apply setIntegral_congr_fun measurableSet_ball
    intro y _
    dsimp only [columnCoord,kernelColumn]
    rw [inner_plane_integral,mul_comm,← integral_const_mul]
    simp only [mul_assoc]
  · simp only [initialAction,integral_mul_const]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## InitialRowMoment -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {T s t K : ℝ}

variable {σ q : ℂ → ℝ} (hc : ContinuousOn σ (closedBall 0 1))
variable (hq : ContinuousOn q (closedBall 0 1))

variable {F : ℂ → ℂ → ℝ} (hf : Continuous (Function.uncurry F))

def columnMass (F : ℂ → ℂ → ℝ) (x : ℂ) := ∫ y in D, F y x

def columnSize (F : ℂ → ℂ → ℝ) (x : ℂ) := ∫ y in D, ‖F y x‖

def columnSpread (F : ℂ → ℂ → ℝ) (x : ℂ) := ∫ y in D, ‖y-x‖ * ‖F y x‖

include hf in
theorem fixed_cont (x : ℂ) : Continuous (fun y => F y x) :=
  hf.comp (continuous_id.prodMk continuous_const)

include hf in
theorem action_bounded (f : Test) (h : ∀ z, ‖f.val z‖ ≤ K) (x : ℂ) :
    ‖initialAction F f.val x‖ ≤ K * columnSize F x := by
  have hi := fixed_cont hf x
  rw [initialAction,columnSize,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
    (disk_int ((smooth f).continuous.mul hi).norm)
    (disk_int (continuous_const.mul hi.norm)) measurableSet_ball ?_)
  intro y _
  dsimp only
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (h y) (norm_nonneg _)

include hf in
theorem action_error (f : Test) (h : ∀ z ∈ D, ‖fderiv ℝ f.val z‖ ≤ K)
    {x : ℂ} (hx : x ∈ D) :
    ‖initialAction F f.val x - f.val x * columnMass F x‖ ≤ K * columnSpread F x := by
  have hi := fixed_cont hf x
  have ha := (smooth f).continuous.mul hi
  have hb := (continuous_const (y := f.val x)).mul hi
  rw [initialAction,columnMass,columnSpread,← integral_const_mul,
    ← integral_sub (disk_int ha) (disk_int hb),← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
    (disk_int (ha.sub hb).norm) (disk_int (continuous_const.mul ((continuous_id.sub continuous_const).norm.mul hi.norm))) measurableSet_ball ?_)
  intro y hy
  dsimp only
  rw [← sub_mul,norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((convex_ball (0:ℂ) (1:ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (smooth f).differentiable (by simp) z) h hx hy) (norm_nonneg _)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## InitialRowWeak -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {T s t K : ℝ}

variable {σ q : ℂ → ℝ} (hc : ContinuousOn σ (closedBall 0 1))
variable (hq : ContinuousOn q (closedBall 0 1))

variable {G : ℝ → ℂ → ℂ → ℝ} (hG : ∀ s, Continuous (Function.uncurry (G s)))

/-- Approximation of the identity in the output variable, tested at each input. -/
def initialMoments (G : ℝ → ℂ → ℂ → ℝ) (q : ℂ → ℝ) : Prop :=
  (∃ B : ℝ, ∀ᶠ s in 𝓝[>] 0, ∀ x ∈ D, columnSize (G s) x ≤ B) ∧
  ∀ x ∈ D, Tendsto (fun s => columnMass (G s) x) (𝓝[>] 0) (𝓝 (q x)) ∧
    Tendsto (fun s => columnSpread (G s) x) (𝓝[>] 0) (𝓝 0)

include hG in
theorem action_limit (hi : initialMoments G q) (f : Test) {x : ℂ} (hx : x ∈ D) :
    Tendsto (fun s => initialAction (G s) f.val x) (𝓝[>] 0) (𝓝 (q x * f.val x)) := by
  obtain ⟨M,_,hM⟩ := disk_bounds (smooth f)
  obtain ⟨ha,hb⟩ := hi.2 x hx
  have h : Tendsto (fun s => initialAction (G s) f.val x - f.val x * columnMass (G s) x)
      (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun s => action_error (hG s) f (fun z hz => (hM z hz).2) hx)
      (by simpa only [mul_zero] using hb.const_mul M)
  rw [mul_comm]
  simpa only [sub_add_cancel,zero_add] using h.add (ha.const_mul (f.val x))

theorem initial_weak (hi : initialMoments G q) (f : Test) (i : ℕ) :
    Tendsto (fun s => ⟪kernelRow hc (hG s) i,values f⟫_ℝ)
      (𝓝[>] 0) (𝓝 ⟪probeMode hc hq i,values f⟫_ℝ) := by
  obtain ⟨B,hB⟩ := hi.1
  obtain ⟨A,ha,hA⟩ := amplitude_bound f
  simp_rw [initial_swap,initial_probe_test]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => A*B * ‖areaMode hc i x‖) ?_ ?_
    ((disk_int_lp (Subset.refl D) (areaMode hc i)).norm.const_mul _) ?_
  · exact Eventually.of_forall fun s =>
      (initial_cont (hG s) (smooth f).continuous).aestronglyMeasurable.mul
        (Lp.memLp (areaMode hc i)).1.restrict
  · filter_upwards [hB] with s hs
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((action_bounded (hG s) f hA x).trans
      (mul_le_mul_of_nonneg_left (hs x hx) ha)) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact (action_limit hG hi f hx).mul_const (areaMode hc i x)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## InitialRowStrong -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {T s t K : ℝ}

variable {σ q : ℂ → ℝ} (hc : ContinuousOn σ (closedBall 0 1))
variable (hq : ContinuousOn q (closedBall 0 1))

variable {G : ℝ → ℂ → ℂ → ℝ} (hG : ∀ s, Continuous (Function.uncurry (G s)))

theorem initial_strong (hi : initialMoments G q) (ht : 0 < T)
    {R : ℝ → ℂ → ℂ → ℝ} (hR : ∀ s, Continuous (Function.uncurry (R s)))
    (hd : ∀ s ∈ Ioo 0 T, ∀ i, HasDerivAt (fun u => kernelRow hc (hG u) i)
      (kernelRow hc (hR s) i - minMax σ i • kernelRow hc (hG s) i) s)
    (hr : ∀ s ∈ Ioo 0 T, (∫ y in D, ∫ x in D, (R s y x)^2) ≤ K) (i : ℕ) :
    Tendsto (fun s => kernelRow hc (hG s) i) (𝓝[>] 0) (𝓝 (probeMode hc hq i)) := by
  have hk (s : ℝ) (hs : s ∈ Ioo 0 T) : ‖kernelRow hc (hR s) i‖^2 ≤ K := by
    simpa only [Finset.sum_singleton] using
      (kernelRow_bessel hc (hR s) {i}).trans (hr s hs)
  obtain ⟨u,hu⟩ := row_existence (a := fun s => kernelRow hc (hG s) i)
    (r := fun s => kernelRow hc (hR s) i) (minMax_pos hc i).le ht
    (fun s hs => hd s hs i) hk
  have he : u ∈ diskSpace hc := by
    apply (show IsClosed (diskSpace hc : Set Plain) from
      Submodule.isClosed_topologicalClosure _).mem_of_tendsto hu
    exact Eventually.of_forall fun s => (disk_support hc _).mpr (kernelRow_supported hc (hG s) i)
  have hi' : u = probeMode hc hq i := by
    apply initial_unique hc he (initial_probe hc hq i)
    intro f
    exact tendsto_nhds_unique (hu.inner tendsto_const_nhds) (initial_weak hc hq hG hi f i)
  rwa [← hi']

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## InitialRowCriterion -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {σ : ℂ → ℝ} (hc : Continuous σ)
variable {T t s : ℝ} {G V R : ℝ → ℂ → ℂ → ℝ}
variable (hG : ∀ s, Continuous (Function.uncurry (G s)))
variable (hV : ∀ s, Continuous (Function.uncurry (V s)))
variable (hR : ∀ s, Continuous (Function.uncurry (R s)))

variable {F : ℂ → ℂ → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry F))
variable (hσ : ContDiff ℝ ∞ σ)

variable (ha : ∀ t, ContDiff ℝ ∞ (Function.uncurry (G t)))
variable (hb : ∀ t ∈ Ioo 0 T, ∀ y x, ContDiffAt ℝ 1 (spaceTime G) (t,y,x))

variable (hz : ∀ t ∈ Ioo 0 T, ∀ y z : ℂ, ‖z‖ = 1 → G t y z = 0)

open Asymptotics
variable {q : ℂ → ℝ} (hq : ContinuousOn q (closedBall 0 1))
variable {K : ℝ}

include hb hz in
theorem moment_initial (ht : 0 < T) (hi : initialMoments G q)
    (hr : ∀ s ∈ Ioo 0 T, residualSize T σ G s ≤ K) (i : ℕ) :
    Tendsto (fun s => kernelRow hσ.continuous.continuousOn (ha s).continuous i) (𝓝[>] 0)
      (𝓝 (probeMode hσ.continuous.continuousOn hq i)) :=
  initial_strong hσ.continuous.continuousOn hq (fun s => (ha s).continuous) hi ht
    (residual_cont hσ ha hb) (fun _ h => row_equation hσ ha hb hz h) hr i

include ha hb hz hq in
theorem moment_comparison (ht : 0 < T) (hi : initialMoments G q)
    (hr : ∀ s ∈ Ioo 0 T, residualSize T σ G s ≤ K) :
    (fun t => kernelDiagonal G t - localHeat hσ.continuous.continuousOn q t)
      =O[𝓝[>] 0] (fun t : ℝ => t^(1/2:ℝ)) :=
  classical_comparison hσ ha hb hz hq ht (moment_initial hσ ha hb hz hq ht hi hr) hr

include ha hb hz hq in
theorem moment_expansion {a b c : ℝ} (ht : 0 < T) (hi : initialMoments G q)
    (hr : ∀ s ∈ Ioo 0 T, residualSize T σ G s ≤ K)
    (h : hasExpansion (kernelDiagonal G) a b c (1/2)) :
    hasExpansion (localHeat hσ.continuous.continuousOn q) a b c (1/2) :=
  classical_expansion hσ ha hb hz hq ht (moment_initial hσ ha hb hz hq ht hi hr) hr h

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ParabolicDiskScale -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {T s t K : ℝ}

variable {x y z : ℂ} {G : ℝ → ℂ → ℂ → ℝ} (hG : ∀ t, Continuous (Function.uncurry (G t)))
variable {q a : ℂ → ℝ}

def zoomPoint (t : ℝ) (x z : ℂ) := x + Real.sqrt t • z

def zoomCut (t : ℝ) (x : ℂ) (f : ℂ → ℝ) (z : ℂ) := t * D.indicator f (zoomPoint t x z)

theorem zoom_integral (ht : 0 < t) (x : ℂ) (f : ℂ → ℝ) :
    (∫ z, zoomCut t x f z) = ∫ y in D, f y := by
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ)
    (fun z => D.indicator f (x+z)) (Real.sqrt t) (hR := Real.sqrt_nonneg _)
  rw [Complex.finrank_real_complex,Real.sq_sqrt ht.le,integral_add_left_eq_self,
    integral_indicator measurableSet_ball,smul_eq_mul] at h
  unfold zoomCut zoomPoint
  rw [integral_const_mul,h,mul_inv_cancel_left₀ ht.ne']

theorem zoom_meas (t : ℝ) (x : ℂ) {f : ℂ → ℝ} (hf : Continuous f) :
    Measurable (zoomCut t x f) :=
  measurable_const.mul ((hf.measurable.indicator measurableSet_ball).comp
    (show Measurable (zoomPoint t x) by unfold zoomPoint; fun_prop))

theorem zoom_limit (x z : ℂ) : Tendsto (fun t => zoomPoint t x z) (𝓝[>] 0) (𝓝 x) := by
  have h : Continuous (fun t => zoomPoint t x z) := by unfold zoomPoint; fun_prop
  simpa only [zoomPoint,Real.sqrt_zero,zero_smul,add_zero] using
    (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

theorem zoom_inside (hx : x ∈ D) (z : ℂ) : ∀ᶠ t in 𝓝[>] 0, zoomPoint t x z ∈ D :=
  (zoom_limit x z).eventually (isOpen_ball.mem_nhds hx)

theorem disk_diameter (hx : x ∈ D) (hy : y ∈ D) : ‖y-x‖ ≤ 2 := by
  rw [D,mem_ball_zero_iff] at hx hy
  exact (norm_sub_le _ _).trans (by linarith)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ParabolicDiskBound -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {T s t K : ℝ}

variable {x y z : ℂ} {G : ℝ → ℂ → ℂ → ℝ} (hG : ∀ t, Continuous (Function.uncurry (G t)))
variable {q a : ℂ → ℝ}

def zoomBound (G : ℝ → ℂ → ℂ → ℝ) (W : ℂ → ℝ) : Prop :=
  ∀ᶠ t in 𝓝[>] 0, ∀ x ∈ D, ∀ z : ℂ, zoomPoint t x z ∈ D →
    ‖t * G t (zoomPoint t x z) x‖ ≤ W z

variable {W : ℂ → ℝ}

theorem zoom_abs (ht : 0 < t) (x z : ℂ) (f : ℂ → ℝ) :
    zoomCut t x (fun y => ‖f y‖) z = ‖zoomCut t x f z‖ := by
  unfold zoomCut
  rw [norm_mul,Real.norm_of_nonneg ht.le]
  by_cases h : zoomPoint t x z ∈ D
  · rw [indicator_of_mem h,indicator_of_mem h]
  · rw [indicator_of_notMem h,indicator_of_notMem h,norm_zero]

theorem zoom_control (hw : ∀ z, 0 ≤ W z) (hb : zoomBound G W) :
    ∀ᶠ t in 𝓝[>] 0, ∀ x ∈ D, ∀ z : ℂ,
      ‖zoomCut t x (fun y => G t y x) z‖ ≤ W z := by
  filter_upwards [hb] with t h x hx z
  unfold zoomCut
  by_cases hh : zoomPoint t x z ∈ D
  · rw [indicator_of_mem hh]
    exact h x hx z hh
  · rw [indicator_of_notMem hh,mul_zero,norm_zero]
    exact hw z

include hG in
theorem zoom_size (hw : ∀ z, 0 ≤ W z) (hi : Integrable W) (hb : zoomBound G W) :
    ∀ᶠ t in 𝓝[>] 0, ∀ x ∈ D, columnSize (G t) x ≤ ∫ z, W z := by
  filter_upwards [zoom_control hw hb,self_mem_nhdsWithin] with t h ht x hx
  have hp : 0 < t := ht
  rw [columnSize,← zoom_integral hp x]
  simp_rw [zoom_abs hp]
  have ha := hi.mono' (zoom_meas t x (fixed_cont (hG t) x)).aestronglyMeasurable
    (ae_of_all _ (h x hx))
  exact integral_mono ha.norm hi (h x hx)

theorem zoom_distance (ht : 0 < t) (x z : ℂ) (f : ℂ → ℝ) :
    zoomCut t x (fun y => ‖y-x‖ * ‖f y‖) z =
      ‖zoomPoint t x z - x‖ * ‖zoomCut t x f z‖ := by
  rw [← zoom_abs ht]
  unfold zoomCut
  by_cases h : zoomPoint t x z ∈ D
  · rw [indicator_of_mem h,indicator_of_mem h,mul_left_comm]
  · rw [indicator_of_notMem h,indicator_of_notMem h,mul_zero,mul_zero]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ParabolicDiskMoments -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {T s t K : ℝ}

variable {x y z : ℂ} {G : ℝ → ℂ → ℂ → ℝ} (hG : ∀ t, Continuous (Function.uncurry (G t)))
variable {q a : ℂ → ℝ}

variable {W : ℂ → ℝ} (hw : ∀ z, 0 ≤ W z) (hi : Integrable W) (hb : zoomBound G W)

include hG hw hi hb in
theorem zoom_mass (hx : x ∈ D) {L : ℂ → ℝ}
    (hl : ∀ z, Tendsto (fun t => t * G t (zoomPoint t x z) x) (𝓝[>] 0) (𝓝 (L z))) :
    Tendsto (fun t => columnMass (G t) x) (𝓝[>] 0) (𝓝 (∫ z, L z)) := by
  have h : Tendsto (fun t => ∫ z, zoomCut t x (fun y => G t y x) z)
      (𝓝[>] 0) (𝓝 (∫ z, L z)) := by
    refine tendsto_integral_filter_of_dominated_convergence W
      (Eventually.of_forall fun t => (zoom_meas t x (fixed_cont (hG t) x)).aestronglyMeasurable)
      ?_ hi (ae_of_all _ fun z => ?_)
    · exact (zoom_control hw hb).mono fun _ he => ae_of_all _ (he x hx)
    · apply (hl z).congr'
      filter_upwards [zoom_inside hx z] with t ht
      rw [zoomCut,indicator_of_mem ht]
  exact h.congr' ((eventually_mem_nhdsWithin).mono fun _ ht => zoom_integral ht x _)

include hG hw hi hb in
theorem zoom_spread (hx : x ∈ D) :
    Tendsto (fun t => columnSpread (G t) x) (𝓝[>] 0) (𝓝 0) := by
  let F := fun t y => ‖y-x‖ * ‖G t y x‖
  have h : Tendsto (fun t => ∫ z, zoomCut t x (F t) z) (𝓝[>] 0)
      (𝓝 (∫ _ : ℂ, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => 2*W z)
      (Eventually.of_forall fun t => (zoom_meas t x
        ((continuous_id.sub continuous_const).norm.mul (fixed_cont (hG t) x).norm)
        ).aestronglyMeasurable) ?_ (hi.const_mul 2) (ae_of_all _ fun z => ?_)
    · filter_upwards [zoom_control hw hb,self_mem_nhdsWithin] with t he ht
      refine ae_of_all _ fun z => ?_
      by_cases hz : zoomPoint t x z ∈ D
      · unfold F
        rw [zoom_distance ht,Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul (disk_diameter hx hz) (he x hx z) (norm_nonneg _) (by norm_num)
      · rw [zoomCut,indicator_of_notMem hz,mul_zero,norm_zero]
        exact mul_nonneg (by norm_num) (hw z)
    · have ht := (((zoom_limit x z).sub_const x).norm).mul_const (W z)
      rw [sub_self,norm_zero,zero_mul] at ht
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
      filter_upwards [zoom_control hw hb,self_mem_nhdsWithin] with t he hp
      unfold F
      rw [zoom_distance hp,Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (he x hx z) (norm_nonneg _)
  rw [integral_zero] at h
  exact h.congr' ((eventually_mem_nhdsWithin).mono fun _ ht => zoom_integral ht x _)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ParabolicDiskProfile -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {T s t K : ℝ}

variable {x y z : ℂ} {G : ℝ → ℂ → ℂ → ℝ} (hG : ∀ t, Continuous (Function.uncurry (G t)))
variable {q a : ℂ → ℝ}

variable {W : ℂ → ℝ} (hw : ∀ z, 0 ≤ W z) (hi : Integrable W) (hb : zoomBound G W)

def diskGaussian (b : ℝ) (z : ℂ) := b / Real.pi * Real.exp (-b * ‖z‖^2)

theorem diskGaussian_pos {b : ℝ} (h : 0 < b) (z : ℂ) : 0 < diskGaussian b z := by
  unfold diskGaussian
  positivity

theorem diskGaussian_mass {b : ℝ} (h : 0 < b) : (∫ z, diskGaussian b z) = 1 := by
  unfold diskGaussian
  rw [integral_const_mul,GaussianFourier.integral_rexp_neg_mul_sq_norm h,
    Complex.finrank_real_complex]
  norm_num
  field_simp

theorem diskGaussian_int {b : ℝ} (h : 0 < b) : Integrable (diskGaussian b) := by
  by_contra hn
  have he := diskGaussian_mass h
  rw [integral_undef hn] at he
  exact zero_ne_one he

def zoomProfile (G : ℝ → ℂ → ℂ → ℝ) (a q : ℂ → ℝ) : Prop :=
  ∀ x ∈ D, ∀ z, Tendsto (fun t => t * G t (zoomPoint t x z) x) (𝓝[>] 0)
    (𝓝 (q x * diskGaussian (a x) z))

include hG hw hi hb in
theorem zoom_moments (ha : ∀ x ∈ D, 0 < a x) (hp : zoomProfile G a q) :
    initialMoments G q := by
  refine ⟨⟨_,zoom_size hG hw hi hb⟩,fun x hx => ⟨?_,zoom_spread hG hw hi hb hx⟩⟩
  have h := zoom_mass hG hw hi hb hx (hp x hx)
  rw [integral_const_mul,diskGaussian_mass (ha x hx),mul_one] at h
  exact h

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ParabolicDiskImage -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {T s t K : ℝ}

variable {x y z : ℂ} {G : ℝ → ℂ → ℂ → ℝ} (hG : ∀ t, Continuous (Function.uncurry (G t)))
variable {q a : ℂ → ℝ}

variable (ha : ContDiff ℝ ∞ a) (hq : ContDiff ℝ ∞ q)
variable (hp : ∀ x ∈ closedBall (0:ℂ) 1, 0 < a x)

def imageFactor (a : ℂ → ℝ) (t : ℝ) (y x : ℂ) :=
  1 - Real.exp (-(a y * slack y * slack x * t⁻¹))

def diskImage (a q : ℂ → ℝ) (t : ℝ) (y x : ℂ) :=
  q y * (a y / Real.pi) * Real.exp (-a y * ‖y-x‖^2 * t⁻¹) * imageFactor a t y x / t

theorem slack_pos (hx : x ∈ D) : 0 < slack x := by
  rw [D,mem_ball_zero_iff] at hx
  unfold slack
  nlinarith [norm_nonneg x]

theorem image_boundary (a q : ℂ → ℝ) (t : ℝ) (y : ℂ) (hx : ‖x‖ = 1) :
    diskImage a q t y x = 0 := by
  simp [diskImage,imageFactor,slack,hx]

include hp in
theorem image_range (ht : 0 < t) (hx : x ∈ D) (hy : y ∈ D) :
    ‖imageFactor a t y x‖ ≤ 1 := by
  have h := hp y (ball_subset_closedBall hy)
  have he : Real.exp (-(a y * slack y * slack x * t⁻¹)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg
      (mul_nonneg (mul_nonneg h.le (slack_pos hy).le) (slack_pos hx).le) (by positivity)))
  rw [imageFactor,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr he)]
  exact sub_le_self _ (Real.exp_pos _).le

theorem image_scale (ht : 0 < t) (a q : ℂ → ℝ) (x z : ℂ) :
    t * diskImage a q t (zoomPoint t x z) x =
      q (zoomPoint t x z) * diskGaussian (a (zoomPoint t x z)) z *
        imageFactor a t (zoomPoint t x z) x := by
  have he : ‖zoomPoint t x z-x‖^2 = t*‖z‖^2 := by
    rw [zoomPoint,add_sub_cancel_left,norm_smul,mul_pow,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt ht.le]
  rw [diskImage,mul_div_cancel₀ _ ht.ne',he,diskGaussian]
  have hid (b : ℝ) : -b * (t * ‖z‖^2) * t⁻¹ = -b * ‖z‖^2 := by field_simp
  rw [hid,mul_assoc (q _)]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ParabolicDiskLimit -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {T s t K : ℝ}

variable {x y z : ℂ} {G : ℝ → ℂ → ℂ → ℝ} (hG : ∀ t, Continuous (Function.uncurry (G t)))
variable {q a : ℂ → ℝ}

variable (ha : ContDiff ℝ ∞ a) (hq : ContDiff ℝ ∞ q)
variable (hp : ∀ x ∈ closedBall (0:ℂ) 1, 0 < a x)

include ha hp in
theorem image_tends (hx : x ∈ D) (z : ℂ) :
    Tendsto (fun t => imageFactor a t (zoomPoint t x z) x) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous (fun y => a y * slack y * slack x) :=
    (ha.continuous.mul slack_smooth.continuous).mul continuous_const
  have he := (hc.tendsto x).comp (zoom_limit x z)
  have h := hp x (ball_subset_closedBall hx)
  have hm := he.pos_mul_atTop (mul_pos (mul_pos h (slack_pos hx)) (slack_pos hx))
    tendsto_inv_nhdsGT_zero
  have hi := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hm)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub hi

include ha hq hp in
theorem image_profile : zoomProfile (diskImage a q) a q := by
  intro x hx z
  have hc : Continuous (fun y => q y * diskGaussian (a y) z) := by
    unfold diskGaussian
    have h₁ := ha.continuous
    have h₂ := hq.continuous
    fun_prop
  have he := ((hc.tendsto x).comp (zoom_limit x z)).mul (image_tends ha hp hx z)
  rw [mul_one] at he
  exact he.congr' (eventually_mem_nhdsWithin.mono fun _ ht => (image_scale ht a q x z).symm)

include ha hq in
theorem image_smooth (t : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (diskImage a q t)) := by
  have hu : ContDiff ℝ ∞ (fun p : ℂ × ℂ => ‖p.1-p.2‖^2) :=
    ContDiff.norm_sq ℝ (contDiff_fst.sub contDiff_snd)
  have hv := slack_smooth
  change ContDiff ℝ ∞ (fun p : ℂ × ℂ => diskImage a q t p.1 p.2)
  unfold diskImage imageFactor
  fun_prop

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ParabolicDiskStart -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {T s t K : ℝ}

variable {x y z : ℂ} {G : ℝ → ℂ → ℂ → ℝ} (hG : ∀ t, Continuous (Function.uncurry (G t)))
variable {q a : ℂ → ℝ}

variable (ha : ContDiff ℝ ∞ a) (hq : ContDiff ℝ ∞ q)
variable (hp : ∀ x ∈ closedBall (0:ℂ) 1, 0 < a x)

include ha hq hp in
theorem image_domination : ∃ W : ℂ → ℝ, (∀ z, 0 ≤ W z) ∧ Integrable W ∧
    zoomBound (diskImage a q) W := by
  have hk := isCompact_closedBall (0:ℂ) 1
  obtain ⟨u,hu,hmin⟩ := hk.exists_isMinOn (nonempty_closedBall.mpr zero_le_one)
    ha.continuous.continuousOn
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn
    (hq.continuous.mul (ha.continuous.div_const Real.pi)).continuousOn
  have hc := (norm_nonneg _).trans (hC u hu)
  have hb := hp u hu
  refine ⟨fun z => C * Real.exp (-a u * ‖z‖^2),fun z => by positivity,?_,?_⟩
  · have h := (diskGaussian_int hb).const_mul (C * (Real.pi / a u))
    convert h using 1
    funext z
    unfold diskGaussian
    field_simp
  · filter_upwards [self_mem_nhdsWithin] with t ht x hx z hy
    have ht' : 0 < t := ht
    rw [image_scale ht',norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (image_range hp ht' hx hy)).trans ?_
    rw [diskGaussian,← mul_assoc,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    have hy' := ball_subset_closedBall hy
    exact mul_le_mul (hC _ hy') (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (hmin hy')) (sq_nonneg _)))
      (Real.exp_pos _).le hc

include ha hq hp in
theorem image_moments : initialMoments (diskImage a q) q := by
  obtain ⟨W,hw,hi,hb⟩ := image_domination ha hq hp
  exact zoom_moments (fun t => (image_smooth ha hq t).continuous) hw hi hb
    (fun x hx => hp x (ball_subset_closedBall hx)) (image_profile ha hq hp)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ParabolicDiskMetric -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {T s t K : ℝ}

variable {x y z : ℂ} {G : ℝ → ℂ → ℂ → ℝ} (hG : ∀ t, Continuous (Function.uncurry (G t)))
variable {q a : ℂ → ℝ}

variable (ha : ContDiff ℝ ∞ a) (hq : ContDiff ℝ ∞ q)
variable (hp : ∀ x ∈ closedBall (0:ℂ) 1, 0 < a x)

include ha hq in
theorem image_regular (ht : 0 < t) (y x : ℂ) :
    ContDiffAt ℝ ∞ (spaceTime (diskImage a q)) (t,y,x) := by
  have hu : ContDiff ℝ ∞ (fun p : ℝ × ℂ × ℂ => ‖p.2.1-p.2.2‖^2) :=
    ContDiff.norm_sq ℝ ((contDiff_fst.comp contDiff_snd).sub (contDiff_snd.comp contDiff_snd))
  have hv := slack_smooth
  have hn : (t,y,x).1 ≠ 0 := ht.ne'
  unfold spaceTime diskImage imageFactor
  fun_prop (disch := first | exact hn | positivity)

def inverseWidth (σ : ℂ → ℝ) (y : ℂ) := Real.exp (2 * σ y) / 4

theorem width_positive (σ : ℂ → ℝ) (y : ℂ) : 0 < inverseWidth σ y := by
  unfold inverseWidth
  positivity

theorem width_smooth {σ : ℂ → ℝ} (hσ : ContDiff ℝ ∞ σ) : ContDiff ℝ ∞ (inverseWidth σ) := by
  unfold inverseWidth
  fun_prop

include hq in
theorem conformal_moments {σ : ℂ → ℝ} (hσ : ContDiff ℝ ∞ σ) :
    initialMoments (diskImage (inverseWidth σ) q) q :=
  image_moments (width_smooth hσ) hq (fun y _ => width_positive σ y)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ImageDiagonalArea -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {T s t K : ℝ}

open scoped Real
open Asymptotics

theorem slack_polar (g : ℝ → ℝ) :
    (∫ z in D, g (slack z)) = (∫ r in Ioo (0:ℝ) 1, r * g (1-r^2)) * (2*π) := by
  let k : ℝ → ℝ := fun _ => 1
  let f := (Iio (1:ℝ)).indicator (fun r => r * g (1-r^2))
  rw [← integral_indicator measurableSet_ball,← Complex.integral_comp_polarCoord_symm,
    show polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-π) π from rfl]
  calc
    _ = ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, f p.1 * k p.2 := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      have hpos : 0 < p.1 := hp.1
      have he : Complex.polarCoord.symm p ∈ D ↔ p.1 < 1 := by
        rw [D,mem_ball,dist_zero_right,Complex.norm_polarCoord_symm,abs_of_pos hpos]
      by_cases h : p.1 < 1
      · simp only [k,f,indicator_of_mem (he.mpr h),indicator_of_mem (show p.1 ∈ Iio 1 from h),
          slack,Complex.norm_polarCoord_symm,abs_of_pos hpos,smul_eq_mul,mul_one]
      · simp only [k,f,indicator_of_notMem (mt he.mp h),
          indicator_of_notMem (show p.1 ∉ Iio 1 from h),smul_zero,zero_mul]
    _ = _ := by
      rw [Measure.volume_eq_prod,setIntegral_prod_mul]
      unfold f k
      rw [setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio,setIntegral_const,
        smul_eq_mul,mul_one,Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
      ring

theorem slack_integral {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ z in D, g (slack z)) = π * ∫ u in Ioc (0:ℝ) 1, g u := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := (0:ℝ)) (b := 1)
    (f := fun x => 1-x^2) (f' := fun x => -(2*x))
    (fun x _ => by simpa using ((hasDerivAt_id' x).pow 2).const_sub (1:ℝ))
    (by fun_prop) hg
  norm_num only [zero_pow,one_pow,sub_zero,sub_self] at h
  rw [intervalIntegral.integral_symm 0 1,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one] at h
  have he : (∫ x in Ioc (0:ℝ) 1, (g ∘ (fun y => 1-y^2)) x * -(2*x)) =
      -2 * ∫ x in Ioc (0:ℝ) 1, x * g (1-x^2) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x _
    simp only [Function.comp_apply]
    ring
  rw [slack_polar,← integral_Ioc_eq_integral_Ioo]
  linear_combination -π * h + π * he

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ImageDiagonalTail -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {T s t K : ℝ}

open scoped Real
open Asymptotics

def halfGaussian (t u : ℝ) := Real.exp (-(1/(4*t))*u^2)

def imageTail (t : ℝ) := ∫ u in Ioi (1:ℝ), halfGaussian t u

theorem halfGaussian_int (ht : 0 < t) : Integrable (halfGaussian t) :=
  integrable_exp_neg_mul_sq (by positivity)

theorem halfGaussian_mass (t : ℝ) :
    (∫ u in Ioi (0:ℝ), halfGaussian t u) = Real.sqrt π * Real.sqrt t := by
  unfold halfGaussian
  rw [integral_gaussian_Ioi,show π / (1/(4*t)) = π * (2^2*t) by rw [one_div,div_inv_eq_mul]; ring,
    Real.sqrt_mul Real.pi_pos.le,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2^2),
    Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem halfGaussian_truncated (ht : 0 < t) :
    (∫ u in Ioc (0:ℝ) 1, halfGaussian t u) = Real.sqrt π * Real.sqrt t - imageTail t := by
  have he := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    ((halfGaussian_int ht).integrableOn (s := Ioc (0:ℝ) 1))
    ((halfGaussian_int ht).integrableOn (s := Ioi (1:ℝ)))
  rw [Ioc_union_Ioi_eq_Ioi zero_le_one,halfGaussian_mass t] at he
  exact eq_sub_of_add_eq he.symm

theorem halfGaussian_decay (ht : 0 < t) {u : ℝ} (hu : 1 < u) :
    halfGaussian t u ≤ 8*t * halfGaussian (2*t) u := by
  let v := 1/(8*t)*u^2
  have he : 1 ≤ 8*t * Real.exp v := by
    have h : 1 ≤ 8*t * v := by
      unfold v
      rw [← mul_assoc,mul_one_div_cancel (by positivity : 8*t ≠ 0),one_mul]
      nlinarith
    exact h.trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp v)) (by positivity))
  refine (le_mul_of_one_le_left (by unfold halfGaussian; positivity) he).trans_eq ?_
  rw [halfGaussian,halfGaussian,mul_assoc,← Real.exp_add]
  unfold v
  congr 2
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ImageDiagonalFlat -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {T s t K : ℝ}

open scoped Real
open Asymptotics

theorem imageTail_nonneg (t : ℝ) : 0 ≤ imageTail t :=
  integral_nonneg (fun _ => (Real.exp_pos _).le)

theorem imageTail_le (ht : 0 < t) :
    imageTail t ≤ 8*t * (Real.sqrt π * Real.sqrt (2*t)) := by
  have hm : 0 < 2*t := by positivity
  rw [← halfGaussian_mass (2*t),← integral_const_mul]
  have h := ((halfGaussian_int hm).const_mul (8*t))
  refine le_trans ?_ (setIntegral_mono_set (h.integrableOn (s := Ioi 0))
    (ae_of_all _ fun x => mul_nonneg (by positivity) (Real.exp_pos _).le)
    (Ioi_subset_Ioi zero_le_one).eventuallyLE)
  exact setIntegral_mono_on (halfGaussian_int ht).integrableOn h.integrableOn measurableSet_Ioi
    (fun _ hu => halfGaussian_decay ht hu)

def flatImage := diskImage (fun _ => 1/4) (fun _ => 1)

theorem flatImage_diagonal (y : ℂ) (t : ℝ) :
    flatImage t y y = (1 / (4*π*t)) * (1 - halfGaussian t (slack y)) := by
  have he (u : ℝ) : -(1/4 * u * u * t⁻¹) = -(1/(4*t)) * u^2 := by ring
  simp only [flatImage,diskImage,imageFactor,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    mul_zero,zero_mul,Real.exp_zero,he,halfGaussian]
  ring

end DiskDet.Sobolev.DirichletHeat

end
end
