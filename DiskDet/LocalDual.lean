import DiskDet.SobolevRecovery

/-! # A local negative Sobolev space on the open disk

On each concentric subdisk, use the closed Dirichlet subspace generated
by tests in the subdisk. Its continuous dual is represented isometrically
by that subspace. Coherent local Riesz vectors form a closed subspace of
the countable product with its product topology. -/

open MeasureTheory Metric Filter Topology InnerProductSpace
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 30000
set_option maxHeartbeats 450000
namespace DiskDet.Sobolev

noncomputable section

/-- The n-th disk has radius `1-1/(n+2)`. -/
def localRadius (n : ℕ) : ℝ := 1 - 1 / (((n+1 : ℕ) : ℝ) + 1)

theorem localRadius_pos (n : ℕ) : 0 < localRadius n := by
  unfold localRadius
  rw [sub_pos, div_lt_iff₀ (by positivity)]
  simp
  positivity

theorem localRadius_lt_one (n : ℕ) : localRadius n < 1 := by
  unfold localRadius
  exact sub_lt_self _ (by positivity)

theorem localRadius_mono : StrictMono localRadius := by
  intro i j hij
  unfold localRadius
  apply sub_lt_sub_left
  exact one_div_lt_one_div_of_lt (by positivity) (by gcongr)

theorem localRadius_limit : Tendsto localRadius atTop (𝓝 1) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h

theorem local_test_support (t : Test) :
    ∃ n, tsupport t.val ⊆ ball (0 : ℂ) (localRadius n) := by
  rcases (tsupport t.val).eq_empty_or_nonempty with he | hn
  · exact ⟨0, by simp [he]⟩
  obtain ⟨x, hx, hm⟩ := (compact t).exists_isMaxOn hn continuous_norm.continuousOn
  obtain ⟨n, h⟩ := (localRadius_limit.eventually_const_lt
    (mem_ball_zero_iff.mp (inside t hx))).exists
  exact ⟨n, fun z hz => mem_ball_zero_iff.mpr ((hm hz).trans_lt h)⟩

/-- The Dirichlet space on a smaller disk, realized by zero extension. -/
def localStage (n : ℕ) : Submodule ℝ H0 :=
  (Submodule.span ℝ {u | ∃ t : Test, tsupport t.val ⊆ ball (0 : ℂ) (localRadius n) ∧
    into t = u}).topologicalClosure

instance localStage_complete (n : ℕ) : CompleteSpace (localStage n) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

theorem localStage_mono : Monotone localStage := by
  intro i j hij
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨t, ht.trans (ball_subset_ball (localRadius_mono.monotone hij)), rfl⟩

theorem into_localStage (t : Test) {n : ℕ}
    (h : tsupport t.val ⊆ ball (0 : ℂ) (localRadius n)) : into t ∈ localStage n :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨t,h,rfl⟩)


/-- Local dual vectors are stored in the ambient Hilbert space. -/
abbrev LocalProduct := ℕ → H0

/-- The restrictions agree on every smaller disk. Taking `m = n`
also forces each Riesz representative to lie in its own stage. -/
def coherent : Submodule ℝ LocalProduct where
  carrier := {x | ∀ n m : ℕ, n ≤ m → (localStage n).starProjection (x m) = x n}
  zero_mem' := by intro n m _; exact map_zero _
  add_mem' := by
    intro x y hx hy n m h
    rw [Pi.add_apply, Pi.add_apply, map_add, hx n m h, hy n m h]
  smul_mem' := by
    intro c x hx n m h
    rw [Pi.smul_apply, Pi.smul_apply, map_smul, hx n m h]

theorem isClosed_coherent : IsClosed (coherent : Set LocalProduct) := by
  change IsClosed {x : LocalProduct | ∀ n m : ℕ, n ≤ m →
    (localStage n).starProjection (x m) = x n}
  simp only [Set.setOf_forall]
  refine isClosed_iInter fun n => isClosed_iInter fun m => isClosed_iInter fun _ => ?_
  exact isClosed_eq ((localStage n).starProjection.continuous.comp (continuous_apply m))
    (continuous_apply n)

/-- Local negative Sobolev space with the topology of convergence on each disk. -/
abbrev LocalDual := ↥coherent

instance localDual_complete : CompleteSpace LocalDual := isClosed_coherent.completeSpace_coe

instance localDual_second : SecondCountableTopology LocalDual :=
  TopologicalSpace.Subtype.secondCountableTopology (coherent : Set LocalProduct)

instance localDual_borel : BorelSpace LocalDual :=
  Subtype.borelSpace (fun x : LocalProduct => x ∈ coherent)

instance localDual_metrizable : TopologicalSpace.MetrizableSpace LocalDual :=
  TopologicalSpace.MetrizableSpace.subtype (coherent : Set LocalProduct)

/-- Restriction to all disks. -/
def localCode : H0 →L[ℝ] LocalDual :=
  (ContinuousLinearMap.pi (fun n => (localStage n).starProjection)).codRestrict
    coherent (by
      intro u n m h
      exact congrArg (fun f : H0 →L[ℝ] H0 => f u)
        (Submodule.starProjection_comp_starProjection_of_le (localStage_mono h)))

theorem measurable_localCode : Measurable localCode := localCode.continuous.measurable

def localRead (t : Test) : LocalDual →L[ℝ] ℝ :=
  (innerSL ℝ (into t)).comp ((ContinuousLinearMap.proj (local_test_support t).choose).comp
    coherent.subtypeL)

theorem localRead_code (t : Test) (u : H0) :
    localRead t (localCode u) = readTest t u :=
  Submodule.inner_orthogonalProjection_eq_of_mem_left
    (⟨into t, into_localStage t (local_test_support t).choose_spec⟩ :
      localStage (local_test_support t).choose) u

theorem localCode_injective : Function.Injective localCode := by
  intro u v huv
  have h : (fun a : H0 => ⟪a, u⟫_ℝ) = (fun a : H0 => ⟪a, v⟫_ℝ) := by
    apply dense_into.equalizer (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)
    funext t
    change readTest t u = readTest t v
    rw [← localRead_code, ← localRead_code, huv]
  exact ext_inner_left ℝ fun a => congrFun h a

/-- The coefficient factors through the restriction for the compactly
supported negative Laplacian of the test. -/
def localCoefficient (t : Test) : LocalDual →L[ℝ] ℝ :=
  (2 * Real.pi)⁻¹ • localRead (negativeLap t)

theorem localCoefficient_code (t : Test) (u : H0) :
    localCoefficient t (localCode u) = coefficient t u := by
  simp only [localCoefficient, coefficient, ContinuousLinearMap.smul_apply, localRead_code]

theorem localDual_mem (u : LocalDual) (n : ℕ) : u.val n ∈ localStage n := by
  rw [← u.property n n le_rfl]
  exact Submodule.starProjection_apply_mem _ _

private theorem stage_pairing (u : LocalDual) {n m : ℕ} (hnm : n ≤ m)
    {v : H0} (hv : v ∈ localStage n) :
    ⟪v, u.val n⟫_ℝ = ⟪v, u.val m⟫_ℝ := by
  rw [← u.property n m hnm]
  exact Submodule.inner_orthogonalProjection_eq_of_mem_left (⟨v,hv⟩ : localStage n) (u.val m)

/-- Evaluating a compact test is independent of the containing disk. -/
theorem localRead_eq (t : Test) (u : LocalDual) {n : ℕ}
    (h : tsupport t.val ⊆ ball (0 : ℂ) (localRadius n)) :
    localRead t u = ⟪into t, u.val n⟫_ℝ := by
  let m := (local_test_support t).choose
  change ⟪into t, u.val m⟫_ℝ = _
  rcases le_total m n with hmn | hnm
  · exact stage_pairing u hmn (into_localStage t (local_test_support t).choose_spec)
  · exact (stage_pairing u hnm (into_localStage t h)).symm

/-- Local weak harmonicity is distributional harmonicity on every test. -/
def LocalHarmonic (u : LocalDual) : Prop := ∀ t : Test, localRead (negativeLap t) u = 0

theorem localHarmonic_iff (u : LocalDual) :
    LocalHarmonic u ↔ ∀ t : Test, localCoefficient t u = 0 := by
  unfold LocalHarmonic localCoefficient
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, mul_eq_zero, inv_eq_zero,
    ne_of_gt (show 0 < 2 * Real.pi by positivity), false_or]

theorem isClosed_localHarmonic : IsClosed {u | LocalHarmonic u} := by
  simp only [LocalHarmonic, Set.setOf_forall]
  exact isClosed_iInter fun t => isClosed_eq (localRead (negativeLap t)).continuous continuous_const

theorem localHarmonic_code (u : H0) : LocalHarmonic (localCode u) ↔ WeakHarmonic u := by
  simp only [LocalHarmonic, WeakHarmonic, localRead_code]

end
end DiskDet.Sobolev
