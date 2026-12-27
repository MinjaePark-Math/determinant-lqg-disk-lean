import DiskDet.WeakQuotient

/-! # The boundary mean is the continuous trace of the classical average

The W¹,² norm topology here is the product L² topology on values and
gradients. We use density of actual smooth restrictions in the graph.
-/
open MeasureTheory Complex Set Metric InnerProductSpace
open scoped RealInnerProductSpace ComplexConjugate ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 750000
noncomputable section
namespace DiskDet.Sobolev.Neumann
open HarmonicMass


def smoothPair (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) : W12 :=
  ⟨(plane f hf.continuous,diskGrad f hf),plane_support f hf.continuous,
    energy_support (smooth_mem hf), weak_smooth f hf⟩

def mean (u : W12) : ℝ := traceMean u.val.1 u.val.2

theorem mean_continuous : Continuous mean := by
  unfold mean traceMean traceIntegral
  fun_prop

theorem mean_smooth (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) :
    mean (smoothPair f hf) = Real.circleAverage f 0 1 := traceMean_smooth f hf

theorem mean_pin (x : Energy) : mean (pinnedPair x) = 0 := traceMean_area x

def smoothSub : Submodule ℝ W12 where
  carrier := {u | ∃ (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f), u = smoothPair f hf}
  zero_mem' := by
    refine ⟨fun _ => 0,contDiff_const,first_injective ?_⟩
    change (0 : Plain) = plane (fun _ => 0) continuous_const
    apply Lp.ext
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℂ),
      plane_ae (fun _ => 0) continuous_const] with z h k
    rw [h,k]
    by_cases hz : z ∈ D <;> simp [hz]
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    refine ⟨f+g,hf.add hg,first_injective ?_⟩
    change plane f hf.continuous + plane g hg.continuous = plane (f+g) (hf.add hg).continuous
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (plane f hf.continuous) (plane g hg.continuous),
      plane_ae f hf.continuous,plane_ae g hg.continuous,
      plane_ae (f+g) (hf.add hg).continuous] with z e h k hfg
    rw [e,Pi.add_apply,h,k,hfg]
    by_cases hz : z ∈ D <;> simp [hz]
  smul_mem' := by
    rintro a _ ⟨f,hf,rfl⟩
    have has : ContDiff ℝ ∞ (a • f) := contDiff_const.smul hf
    refine ⟨a • f,has,first_injective ?_⟩
    change a • plane f hf.continuous = plane (a • f) has.continuous
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul a (plane f hf.continuous),plane_ae f hf.continuous,
      plane_ae (a • f) has.continuous] with z e h k
    rw [e,Pi.smul_apply,h,k]
    by_cases hz : z ∈ D <;> simp [hz]

def pinMap : Energy →L[ℝ] W12 :=
  (area.prod derivMap).codRestrict graph (fun x => (pinnedPair x).property)

theorem dense_pins (x : Energy) : pinnedPair x ∈ smoothSub.topologicalClosure := by
  obtain ⟨B⟩ := has_smooth_basis
  have he (j) : pinMap (basis B j) ∈ smoothSub := by
    cases j with
    | inl i =>
      refine ⟨_,smooth (B.e i),first_injective ?_⟩
      change area (basis B (.inl i)) = plane (B.e i).val (smooth _).continuous
      rw [basis_inl,area_test]
    | inr j =>
      refine ⟨mode j,HarmonicMoments.harmonic_smooth j,first_injective ?_⟩
      change area (basis B (.inr j)) = plane (mode j) (continuous_mode j)
      rw [basis_inr,area_mode]
      rfl
  apply smoothSub.isClosed_topologicalClosure.mem_of_tendsto
    ((basis B).hasSum_repr x |>.mapL pinMap)
  apply Filter.Eventually.of_forall
  intro s
  apply smoothSub.le_topologicalClosure
  exact smoothSub.sum_mem fun i _ => by rw [map_smul]; exact smoothSub.smul_mem _ (he i)

theorem smooth_dense : Dense (smoothSub : Set W12) := by
  intro u
  have he : u = pinnedPair (gradientClass u) + smoothPair (fun _ => mean u) contDiff_const := by
    apply first_injective
    change u.val.1 = area (gradientClass u) + constValue (mean u)
    rw [area_of_class, mean, sub_add_cancel]
  change u ∈ smoothSub.topologicalClosure
  rw [he]
  exact smoothSub.topologicalClosure.add_mem (dense_pins _)
    (smoothSub.le_topologicalClosure (show smoothPair (fun _ => mean u) contDiff_const ∈ smoothSub
      from ⟨_,_,rfl⟩))

theorem mean_unique (T : W12 → ℝ) (hc : Continuous T)
    (h : ∀ f : ℂ → ℝ, ∀ hf : ContDiff ℝ ∞ f,
      T (smoothPair f hf) = Real.circleAverage f 0 1) : T = mean := by
  funext u
  have hs : (smoothSub : Set W12) ⊆ {x | T x = mean x} := by
    rintro _ ⟨f,hf,rfl⟩
    exact (h f hf).trans (mean_smooth f hf).symm
  exact closure_minimal hs (isClosed_eq hc mean_continuous) (smooth_dense u)

/-- The observation of a weak Sobolev class is the ordinary L²
inclusion after subtracting its unique continuous circle mean. -/
theorem observation_weak (u : W12) :
    observation (gradientClass u) = observe (u.val.1 - constValue (mean u)) := by
  rw [← observe_area,ContinuousLinearMap.comp_apply,area_of_class]
  rfl

end DiskDet.Sobolev.Neumann
