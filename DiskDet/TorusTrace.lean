import DiskDet.FourierTrace
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! Direct trace bound by periodization in the enclosing square. -/

open Filter Topology MeasureTheory UnitAddTorus
open scoped InnerProductSpace
namespace DiskDet.FourierTrace

noncomputable section

-- Match the normalized circle measure used by AddCircleMulti.
attribute [local instance] instMeasureSpaceUnitAddCircle

abbrev TorusL2 : Type := Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2)))
abbrev Freq := Fin 2 → ℤ

variable {I K E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup U] [Module ℝ U]

def torusWeight (n : Freq) : ℝ := 1 + (n 0 : ℝ)^2 + (n 1 : ℝ)^2

theorem torusWeight_pos (n : Freq) : 0 < torusWeight n := by unfold torusWeight; positivity

private theorem int_sq : Summable fun n : ℤ => 1 / (1 + (n : ℝ)^2) := by
  apply Summable.of_norm_bounded_eventually
    (Real.summable_one_div_int_pow.mpr (by decide : 1 < 2))
  filter_upwards [eventually_cofinite_ne (0 : ℤ)] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / (1 + (n : ℝ)^2))]
  exact one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_left zero_le_one)

theorem torusWeight_summable : Summable (fun n => 1 / (torusWeight n)^2) := by
  have hinj : Function.Injective (fun n : Freq => (n 0, n 1)) := by
    intro m n h
    have h0 : m 0 = n 0 := congrArg Prod.fst h
    have h1 : m 1 = n 1 := congrArg Prod.snd h
    funext i
    fin_cases i <;> assumption
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _
    ((int_sq.mul_of_nonneg int_sq (fun _ => by positivity)
      (fun _ => by positivity)).comp_injective hinj)
  intro n
  change 1 / (torusWeight n)^2 ≤ 1 / (1 + (n 0 : ℝ)^2) * (1 / (1 + (n 1 : ℝ)^2))
  rw [one_div_mul_one_div]
  apply one_div_le_one_div_of_le (by positivity)
  unfold torusWeight
  rw [sq (1 + (n 0 : ℝ)^2 + (n 1 : ℝ)^2)]
  apply mul_le_mul <;> nlinarith

/-- Complex Fourier coefficient as a continuous map of real spaces. -/
def torusCoeff (n : Freq) : TorusL2 →L[ℝ] ℂ :=
  (innerSL ℂ (mFourierBasis (d := Fin 2) n)).restrictScalars ℝ

theorem torusCoeff_apply (n : Freq) (f : TorusL2) :
    torusCoeff n f = mFourierCoeff f n := by
  rw [← mFourierBasis_repr (d := Fin 2) f n, HilbertBasis.repr_apply_apply]
  rfl

theorem torus_parseval (f : TorusL2) : HasSum (fun n => ‖torusCoeff n f‖^2) (‖f‖^2) := by
  have h := lp.hasSum_norm (by simp : 0 < (2 : ENNReal).toReal)
    ((mFourierBasis (d := Fin 2)).repr f)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
    mFourierBasis_repr] at h
  simp_rw [torusCoeff_apply]
  exact h

private theorem hasSum_parts {f : K ⊕ K → ℝ} {a : ℝ} (hn : ∀ k, 0 ≤ f k)
    (h : HasSum (fun k => f (.inl k) + f (.inr k)) a) : HasSum f a := by
  have hl : Summable (f ∘ Sum.inl) :=
    Summable.of_nonneg_of_le (fun k => hn _) (fun k => le_add_of_nonneg_right (hn _)) h.summable
  have hr : Summable (f ∘ Sum.inr) :=
    Summable.of_nonneg_of_le (fun k => hn _) (fun k => le_add_of_nonneg_left (hn _)) h.summable
  rw [h.unique (hl.hasSum.add hr.hasSum)]
  exact hl.hasSum.sum hr.hasSum

def splitCoeff : Freq ⊕ Freq → TorusL2 →L[ℝ] ℝ :=
  Sum.elim (fun n => Complex.reCLM.comp (torusCoeff n))
    (fun n => Complex.imCLM.comp (torusCoeff n))

def splitWeight : Freq ⊕ Freq → ℝ := Sum.elim torusWeight torusWeight

theorem splitWeight_pos (n) : 0 < splitWeight n := by
  cases n <;> exact torusWeight_pos _

theorem splitWeight_summable : Summable (fun n => 1 / (splitWeight n)^2) :=
  (HasSum.sum (f := fun n => 1 / (splitWeight n)^2)
    torusWeight_summable.hasSum torusWeight_summable.hasSum).summable

theorem split_parseval (f : TorusL2) : HasSum (fun k => (splitCoeff k f)^2) (‖f‖^2) := by
  apply hasSum_parts (fun _ => sq_nonneg _)
  refine (torus_parseval f).congr_fun fun k => ?_
  rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  rfl

private def fullWeight (n : Freq) : ℝ :=
  1 + Real.pi^2 * (n 0 : ℝ)^2 + Real.pi^2 * (n 1 : ℝ)^2

private theorem weight_le_full (n) : torusWeight n ≤ fullWeight n := by
  have hp : 1 ≤ Real.pi^2 := by nlinarith [Real.two_le_pi]
  unfold torusWeight fullWeight
  exact add_le_add (add_le_add le_rfl (le_mul_of_one_le_left (sq_nonneg _) hp))
    (le_mul_of_one_le_left (sq_nonneg _) hp)

private theorem norm_sq_mult (n : ℤ) (z : ℂ) :
    ‖(Real.pi : ℂ) * Complex.I * n * z‖^2 = Real.pi^2 * (n : ℝ)^2 * ‖z‖^2 := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_intCast,
    Complex.norm_I, mul_one, mul_pow, mul_pow, sq_abs, sq_abs]

def HasTorusDerivatives (f : TorusL2) (d : Fin 2 → TorusL2) : Prop :=
  ∀ (i : Fin 2) (n : Freq), mFourierCoeff (d i) n =
    (Real.pi : ℂ) * Complex.I * (n i : ℂ) * mFourierCoeff f n

theorem split_bessel (f : TorusL2) (d : Fin 2 → TorusL2) (hd : HasTorusDerivatives f d)
    (s : Finset (Freq ⊕ Freq)) :
    (∑ k ∈ s, splitWeight k * (splitCoeff k f)^2) ≤ ‖f‖^2 + ‖d 0‖^2 + ‖d 1‖^2 := by
  let w : Freq ⊕ Freq → ℝ := Sum.elim fullWeight fullWeight
  have hw (k) : splitWeight k ≤ w k := by cases k <;> exact weight_le_full _
  have hp (k) : 0 ≤ w k * (splitCoeff k f)^2 :=
    mul_nonneg ((splitWeight_pos k).le.trans (hw k)) (sq_nonneg _)
  have h : HasSum (fun k => w k * (splitCoeff k f)^2) (‖f‖^2 + ‖d 0‖^2 + ‖d 1‖^2) := by
    apply hasSum_parts hp
    refine (((torus_parseval f).add (torus_parseval (d 0))).add
      (torus_parseval (d 1))).congr_fun fun n => ?_
    change fullWeight n * (torusCoeff n f).re^2 + fullWeight n * (torusCoeff n f).im^2 = _
    rw [← mul_add, torusCoeff_apply, torusCoeff_apply, torusCoeff_apply,
      hd 0 n, hd 1 n, norm_sq_mult, norm_sq_mult, Complex.sq_norm, Complex.normSq_apply]
    unfold fullWeight
    ring
  rw [← h.tsum_eq]
  exact (Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (hw k) (sq_nonneg _))).trans
    (h.summable.sum_le_tsum s (fun k _ => hp k))

variable [CompleteSpace E]

/-- Smooth tests alone suffice. Extend only the mass map; the derivative
identities are used solely on the dense test subspace. -/
theorem summable_torus_dense (J : U →ₗ[ℝ] E) (hJ : DenseRange J)
    (F : U →ₗ[ℝ] TorusL2) (D : Fin 2 → U → TorusL2)
    (T : E →L[ℝ] StrongDual ℝ E)
    (hm : ∀ u v, T (J u) (J v) = ⟪F u, F v⟫_ℝ)
    {C : ℝ} (hC : 0 < C)
    (hb : ∀ u, ‖F u‖^2 + ‖D 0 u‖^2 + ‖D 1 u‖^2 ≤ C * ‖J u‖^2)
    (hd : ∀ u, HasTorusDerivatives (F u) (fun i => D i u))
    (e : I → E) (he : Orthonormal ℝ e) :
    Summable (fun j => ‖T (e j)‖^2) := by
  obtain ⟨s, hs⟩ := J.rangeRestrict.exists_rightInverse_of_surjective J.range_rangeRestrict
  have hjs (x : LinearMap.range J) : J (s x) = (x : E) :=
    congrArg Subtype.val (LinearMap.congr_fun hs x)
  let R := LinearMap.range J
  have hr : DenseRange R.subtypeL := by
    apply hJ.mono
    rintro _ ⟨u, rfl⟩
    exact ⟨J.rangeRestrict u, rfl⟩
  have hi : IsUniformInducing R.subtypeL := R.subtypeₗᵢ.isometry.isUniformInducing
  have hF (x : R) : ‖(F.comp s) x‖ ≤ Real.sqrt C * ‖x‖ := by
    rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul hC.le]
    apply Real.le_sqrt_of_sq_le
    have h := hb (s x)
    rw [hjs] at h
    exact le_trans ((le_add_of_nonneg_right (sq_nonneg _)).trans
      (le_add_of_nonneg_right (sq_nonneg _))) h
  let G := ((F.comp s).mkContinuous (Real.sqrt C) hF).extend R.subtypeL hr hi
  have hG (x : R) : G x = F (s x) :=
    ContinuousLinearMap.extend_eq _ _ _ _ x
  have hpair (u v : E) : T u v = ⟪G u, G v⟫_ℝ := by
    refine hr.induction_on₂ (p := fun u v => T u v = ⟪G u, G v⟫_ℝ) ?_ ?_ u v
    · exact isClosed_eq ((T.continuous.comp continuous_fst).clm_apply continuous_snd)
        ((G.continuous.comp continuous_fst).inner (G.continuous.comp continuous_snd))
    · intro x y
      change T x y = ⟪G x, G y⟫_ℝ
      rw [hG, hG, ← hm, hjs, hjs]
  refine summable_dual e he T (fun k => ((splitCoeff k).comp G).toLinearMap)
    splitWeight splitWeight_pos splitWeight_summable hC ?_ ?_
  · intro u v
    rw [hpair]
    exact paired_parseval (fun k => ((splitCoeff k).comp G).toLinearMap) G.toLinearMap
      (fun x => split_parseval (G x)) u v
  · intro u t
    refine hr.induction_on (p := fun u =>
      (∑ k ∈ t, splitWeight k * (splitCoeff k (G u))^2) ≤ C * ‖u‖^2) u ?_ ?_
    · exact isClosed_le (continuous_finset_sum _ fun k _ => continuous_const.mul
        (((splitCoeff k).continuous.comp G.continuous).pow 2))
        (continuous_const.mul (continuous_norm.pow 2))
    · intro x
      change (∑ k ∈ t, splitWeight k * (splitCoeff k (G x))^2) ≤ C * ‖(x : E)‖^2
      rw [hG, ← hjs]
      exact (split_bessel _ _ (hd (s x)) t).trans (hb (s x))

end
end DiskDet.FourierTrace
