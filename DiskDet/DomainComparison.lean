import DiskDet.SpectralCutoff
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! Variational comparison for the unit disk and the surrounding square.
The Dirichlet form domains are closures of the graphs of compactly supported
smooth tests in a common ambient space of functions and their two partial
derivatives. This realizes zero extension without requiring a boundary trace. -/

open MeasureTheory Complex Set Metric
open scoped ENNReal ContDiff InnerProductSpace

namespace DiskDet.DomainComparison

noncomputable section

abbrev PlaneL2 := Lp ℝ 2 (volume : Measure ℂ)
abbrev Graph := PlaneL2 × PlaneL2 × PlaneL2

private def partialD (f : ℂ → ℝ) (v z : ℂ) := fderiv ℝ f z v

private theorem memLp_partial {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (v : ℂ) : MemLp (partialD f v) 2 volume :=
  ((hf.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const)
    |>.memLp_of_hasCompactSupport (hc.fderiv_apply ℝ v)

/-- A smooth test as an ambient triple of its zero-extended values and derivatives. -/
def testGraph (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : Graph :=
  ⟨(hf.continuous.memLp_of_hasCompactSupport hc).toLp f,
   (memLp_partial hf hc 1).toLp _, (memLp_partial hf hc I).toLp _⟩

/-- The test-function realization of the zero-boundary Sobolev form domain. -/
def formDomain (D : Set ℂ) : Submodule ℝ Graph :=
  (Submodule.span ℝ {u | ∃ (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f),
    tsupport f ⊆ D ∧ testGraph f hf hc = u}).topologicalClosure

theorem formDomain_mono {D S : Set ℂ} (h : D ⊆ S) : formDomain D ≤ formDomain S := by
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro u ⟨f, hf, hc, hD, heq⟩
  exact ⟨f, hf, hc, hD.trans h, heq⟩

/-- The mass is the squared L² norm of the first entry, while the unnormalized
Dirichlet energy is the sum of the squared L² norms of both derivatives. -/
def mass (u : Graph) := ‖u.1‖ ^ 2
def energy (u : Graph) := ‖u.2.1‖ ^ 2 + ‖u.2.2‖ ^ 2

/-- Zero extension on the closed form domain fixes the ambient L² graph. -/
def extendZero {D S : Set ℂ} (h : D ⊆ S) : formDomain D →ₗ[ℝ] formDomain S :=
  Submodule.inclusion (formDomain_mono h)

theorem extendZero_preserves_forms {D S : Set ℂ} (h : D ⊆ S) (u : formDomain D) :
    mass (extendZero h u : Graph) = mass (u : Graph) ∧
    energy (extendZero h u : Graph) = energy (u : Graph) := ⟨rfl, rfl⟩

theorem extendZero_isometry {D S : Set ℂ} (h : D ⊆ S) : Isometry (extendZero h) := by
  exact fun _ _ => rfl

/-- The (k+1)-st variational value. A trial injection parametrizes a
(k+1)-dimensional subspace. The zero vector contributes zero to the supremum. -/
def dirichletValue (D : Set ℂ) (k : ℕ) : ℝ≥0∞ :=
  ⨅ (T : (Fin (k+1) → ℝ) →ₗ[ℝ] Graph) (_ : Function.Injective T)
    (_ : LinearMap.range T ≤ formDomain D),
      ⨆ x, ENNReal.ofReal (energy (T x) / mass (T x))

/-- Every disk trial space remains admissible on the containing domain
with exactly the same Rayleigh quotients. -/
theorem dirichletValue_antitone {D S : Set ℂ} (h : D ⊆ S) (k : ℕ) :
    dirichletValue S k ≤ dirichletValue D k := by
  refine le_iInf fun T => le_iInf fun hT => le_iInf fun hr => ?_
  exact iInf_le_of_le T (iInf_le_of_le hT (iInf_le _ (hr.trans (formDomain_mono h))))

def unitDisk : Set ℂ := ball 0 1
def square : Set ℂ := {z | |z.re| < 1 ∧ |z.im| < 1}

theorem disk_subset_square : unitDisk ⊆ square := by
  intro z hz
  have hn : ‖z‖ < 1 := by simpa [unitDisk, mem_ball, dist_zero_right] using hz
  exact ⟨(Complex.abs_re_le_norm z).trans_lt hn, (Complex.abs_im_le_norm z).trans_lt hn⟩

/-- The ordered Rayleigh--Ritz levels of the actual two domains satisfy
domain monotonicity. -/
theorem square_le_disk (k : ℕ) : dirichletValue square k ≤ dirichletValue unitDisk k :=
  dirichletValue_antitone disk_subset_square k

/-- Once the eigenvalues of each domain are identified with its own
variational levels, the containing square gives the reciprocal-square trace
bound. No comparison between the two spectra is required as an input. -/
theorem disk_reciprocal_sq {spectrum : ℕ → ℝ} (e : ℕ ↪ ℕ × ℕ)
    (hdisk : ∀ k, dirichletValue unitDisk k = ENNReal.ofReal (spectrum k))
    (hsquare : ∀ k, dirichletValue square k = ENNReal.ofReal
      ((Real.pi^2/4) * ((((e k).1 : ℝ)+1)^2 + (((e k).2 : ℝ)+1)^2))) :
    Summable (fun k => 1 / (spectrum k)^2) := by
  apply SpectralCutoff.reciprocal_sq_of_square e
  intro k
  have h := square_le_disk k
  rw [hdisk, hsquare] at h
  exact (ENNReal.ofReal_le_ofReal_iff'.mp h).resolve_right (not_le.mpr (by positivity))

def squareFrequency (p : ℕ × ℕ) : ℝ :=
  (Real.pi^2/4) * (((p.1 : ℝ)+1)^2 + ((p.2 : ℝ)+1)^2)

/-- The two Parseval identities for the sine coefficients on the containing
square. The second uses the unnormalized Dirichlet energy. -/
structure SquareExpansion where
  coeff : (ℕ × ℕ) → Graph →ₗ[ℝ] ℝ
  mass_sum : ∀ u ∈ formDomain square, HasSum (fun p => (coeff p u)^2) (mass u)
  energy_sum : ∀ u ∈ formDomain square,
    HasSum (fun p => squareFrequency p * (coeff p u)^2) (energy u)

private theorem mass_pos (A : SquareExpansion) {u : Graph} (hu : u ∈ formDomain square)
    (hne : u ≠ 0) : 0 < mass u := by
  by_contra! hz
  have hz' : mass u = 0 := le_antisymm hz (sq_nonneg _)
  have hcoeff (p) : A.coeff p u = 0 := by
    have hb := le_hasSum (A.mass_sum u hu) p (fun i _ => sq_nonneg _)
    rw [hz'] at hb
    exact sq_eq_zero_iff.mp (le_antisymm hb (sq_nonneg _))
  have hE := (A.energy_sum u hu).tsum_eq.symm
  simp only [hcoeff, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, mul_zero,
    tsum_zero] at hE
  have hu₀ : u.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hz')
  have hu₁ : u.2.1 = 0 := by
    apply norm_eq_zero.mp
    dsimp [energy] at hE
    nlinarith [sq_nonneg ‖u.2.2‖]
  have hu₂ : u.2.2 = 0 := by
    apply norm_eq_zero.mp
    simpa [energy, hu₁] using hE
  exact hne (Prod.ext hu₀ (Prod.ext hu₁ hu₂))

/-- On a (k+1)-dimensional trial space there is a nonzero vector for which
the first floor(sqrt k)² square modes vanish. All remaining modes have
squared frequency at least k+1. This gives a linear lower bound without
choosing an ordering of the square modes, including tied eigenvalues. -/
theorem square_counting_lower (A : SquareExpansion) (k : ℕ) :
    ENNReal.ofReal ((Real.pi^2/4) * ((k:ℝ)+1)) ≤ dirichletValue square k := by
  classical
  refine le_iInf fun T => le_iInf fun hT => le_iInf fun hr => ?_
  let r := Nat.sqrt k
  let low : (Fin (k+1) → ℝ) →ₗ[ℝ] (Fin r × Fin r → ℝ) :=
    LinearMap.pi (fun p => (A.coeff (p.1.val, p.2.val)).comp T)
  have hdim : Module.finrank ℝ (Fin r × Fin r → ℝ) < Module.finrank ℝ (Fin (k+1) → ℝ) := by
    simpa [Module.finrank_fintype_fun_eq_card, r] using Nat.lt_succ_of_le (Nat.sqrt_le k)
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp (LinearMap.ker_ne_bot_of_finrank_lt (f := low) hdim)
  have hu : T x ∈ formDomain square := hr ⟨x, rfl⟩
  have hm := mass_pos A hu (fun h => hx0 (hT ((T.map_zero).symm ▸ h)))
  have zeroLow (p : ℕ × ℕ) (h₁ : p.1 < r) (h₂ : p.2 < r) : A.coeff p (T x) = 0 :=
    congrFun (show low x = 0 from hx) (⟨p.1,h₁⟩, ⟨p.2,h₂⟩)
  have large (i : ℕ) (hi : r ≤ i) : (k:ℝ) + 1 ≤ ((i:ℝ)+1)^2 := by
    have hnat : k+1 ≤ (i+1)^2 :=
      (Nat.lt_succ_sqrt' k).trans_le (Nat.pow_le_pow_left (Nat.succ_le_succ hi) 2)
    exact_mod_cast hnat
  let c := (Real.pi^2/4) * ((k:ℝ)+1)
  have hterm (p : ℕ × ℕ) : c * (A.coeff p (T x))^2 ≤ squareFrequency p * (A.coeff p (T x))^2 := by
    by_cases h₁ : p.1 < r
    · by_cases h₂ : p.2 < r
      · simp [zeroLow p h₁ h₂]
      · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [large p.2 (le_of_not_gt h₂), sq_nonneg ((p.1:ℝ)+1)]
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [large p.1 (le_of_not_gt h₁), sq_nonneg ((p.2:ℝ)+1)]
  have hquot := hasSum_le hterm ((A.mass_sum _ hu).mul_left c) (A.energy_sum _ hu)
  exact le_iSup_of_le x (ENNReal.ofReal_le_ofReal ((le_div_iff₀ hm).mpr hquot))

/-- In the square Fourier formulation it suffices to identify the disk
eigenvalues with their own variational levels. The square comparison,
linear growth estimate, and summation are then conclusions. -/
theorem disk_trace_of_square_expansion (A : SquareExpansion) {spectrum : ℕ → ℝ}
    (hdisk : ∀ k, dirichletValue unitDisk k = ENNReal.ofReal (spectrum k)) :
    Summable (fun k => 1 / (spectrum k)^2) := by
  apply SpectralCutoff.reciprocal_sq_of_linear (a := Real.pi^2/4) (by positivity)
  apply Filter.Eventually.of_forall
  intro k
  have h := (square_counting_lower A k).trans (square_le_disk k)
  rw [hdisk] at h
  exact (ENNReal.ofReal_le_ofReal_iff'.mp h).resolve_right (not_le.mpr (by positivity))

/-- Data of weak Dirichlet eigenfunctions. The orthogonality is in the
value component, and the weak equation pairs the two derivative components. -/
structure DiskModes (spectrum : ℕ → ℝ) where
  mode : ℕ → Graph
  mem : ∀ i, mode i ∈ formDomain unitDisk
  orth : Orthonormal ℝ (fun i => (mode i).1)
  weak : ∀ i (v : Graph), v ∈ formDomain unitDisk →
    ⟪(mode i).2.1, v.2.1⟫_ℝ + ⟪(mode i).2.2, v.2.2⟫_ℝ =
    spectrum i * ⟪(mode i).1, v.1⟫_ℝ

/-- The span of the first k+1 weak eigenfunctions gives the requisite upper
bound on the disk variational value. Completeness is unnecessary here. -/
theorem disk_level_le_eigenvalue {spectrum : ℕ → ℝ} (B : DiskModes spectrum)
    (horder : Monotone spectrum) (k : ℕ) :
    dirichletValue unitDisk k ≤ ENNReal.ofReal (spectrum k) := by
  classical
  let T : (Fin (k+1) → ℝ) →ₗ[ℝ] Graph :=
    { toFun := fun x => ∑ i, x i • B.mode i
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a x => by simp [Finset.smul_sum, smul_smul] }
  have mem (x) : T x ∈ formDomain unitDisk := by
    change ∑ i : Fin (k+1), x i • B.mode i ∈ formDomain unitDisk
    exact Submodule.sum_mem _ fun (i : Fin (k+1)) _ => Submodule.smul_mem _ (x i) (B.mem i)
  have fst (x : Fin (k+1) → ℝ) : (T x).1 = ∑ i, x i • (B.mode i).1 := by
    simp [T, Prod.fst_sum]
  have dx (x : Fin (k+1) → ℝ) : (T x).2.1 = ∑ i, x i • (B.mode i).2.1 := by
    simp [T, Prod.snd_sum, Prod.fst_sum]
  have dy (x : Fin (k+1) → ℝ) : (T x).2.2 = ∑ i, x i • (B.mode i).2.2 := by
    simp [T, Prod.snd_sum]
  have orth : Orthonormal ℝ (fun i : Fin (k+1) => (B.mode i).1) :=
    B.orth.comp Fin.val Fin.val_injective
  have coeff (i : Fin (k+1)) (x) : ⟪(B.mode i).1, (T x).1⟫_ℝ = x i := by
    rw [fst]
    exact orth.inner_right_fintype x i
  have hinj : Function.Injective T := by
    intro x y h
    ext i
    rw [← coeff i x, h, coeff]
  have hT : LinearMap.range T ≤ formDomain unitDisk := by
    rintro _ ⟨x, rfl⟩
    exact mem x
  refine iInf_le_of_le T (iInf_le_of_le hinj (iInf_le_of_le hT (iSup_le fun x => ?_)))
  have hM : mass (T x) = ∑ i, (x i)^2 := by
    rw [mass, ← real_inner_self_eq_norm_sq, fst]
    simpa [sq] using orth.inner_sum x x Finset.univ
  have hE : energy (T x) = ∑ i, x i * (spectrum i * x i) := by
    unfold energy
    simp only [← real_inner_self_eq_norm_sq]
    conv_lhs =>
      congr
      · lhs; rw [dx]
      · lhs; rw [dy]
    simp only [sum_inner, real_inner_smul_left, ← Finset.sum_add_distrib, ← mul_add]
    exact Finset.sum_congr rfl fun i _ => by rw [B.weak _ _ (mem x), coeff]
  have hle : energy (T x) ≤ spectrum k * mass (T x) := by
    rw [hM, hE, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    calc x i * (spectrum i * x i) = spectrum i * (x i)^2 := by ring
         _ ≤ spectrum k * (x i)^2 := mul_le_mul_of_nonneg_right
              (horder (Nat.le_of_lt_succ i.isLt)) (sq_nonneg _)
  by_cases h0 : mass (T x) = 0
  · simp [h0]
  · exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0))).mpr hle)

/-- The k-th eigenvalue of an ordered orthonormal weak disk eigenfamily is
at least π²(k+1)/4, with the index starting at zero. -/
theorem disk_eigenvalue_lower (A : SquareExpansion) {spectrum : ℕ → ℝ}
    (B : DiskModes spectrum) (horder : Monotone spectrum) (k : ℕ) :
    (Real.pi^2/4) * ((k:ℝ)+1) ≤ spectrum k := by
  have h := ((square_counting_lower A k).trans (square_le_disk k)).trans
    (disk_level_le_eigenvalue B horder k)
  exact (ENNReal.ofReal_le_ofReal_iff'.mp h).resolve_right (not_le.mpr (by positivity))

/-- The square sine Parseval identities and the disk weak eigenfunction
equations imply summability for any ordered orthonormal disk eigenfamily. -/
theorem disk_trace_of_weak_modes (A : SquareExpansion) {spectrum : ℕ → ℝ}
    (B : DiskModes spectrum) (horder : Monotone spectrum) :
    Summable (fun k => 1 / (spectrum k)^2) :=
  SpectralCutoff.reciprocal_sq_of_linear (a := Real.pi^2/4) (by positivity)
    (Filter.Eventually.of_forall (disk_eigenvalue_lower A B horder))

/-- With the paper's normalization of the Sobolev inclusion in the energy
eigenbasis, the weak-mode argument gives its trace in every energy basis. -/
theorem sobolev_hasSum_of_weak_modes {E K I : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] (T : E →L[ℝ] K)
    (e : HilbertBasis ℕ ℝ E) (b : HilbertBasis I ℝ E) (A : SquareExpansion) {spectrum : ℕ → ℝ}
    (B : DiskModes spectrum) (horder : Monotone spectrum)
    (hnorm : ∀ k, ‖T (e k)‖ = 2*Real.pi/spectrum k) :
    HasSum (fun j => ‖T (b j)‖^2) (∑' k, (2*Real.pi/spectrum k)^2) := by
  have h := (disk_trace_of_weak_modes A B horder).mul_left ((2*Real.pi)^2)
  have he : (fun k => ‖T (e k)‖^2) = fun k => (2*Real.pi)^2 * (1/(spectrum k)^2) := by
    funext k; rw [hnorm, div_pow]; ring
  simpa only [hnorm] using BasisEnergy.hasSum_of_basis T e b (he ▸ h)

/-- An energy-space realization of the preceding graph model. Its scalar
product is the gradient pairing divided by 2π, and inclusion into its dual
acts by the ordinary L² pairing. For an energy basis obtained by rescaling
the weak eigenfunctions, these two defining pairings determine the singular
values. Hence the trace identity does not require them as input. -/
theorem sobolev_trace_from_pairings {E I : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (A : SquareExpansion) {spectrum : ℕ → ℝ}
    (B : DiskModes spectrum) (horder : Monotone spectrum)
    (rep : E →ₗ[ℝ] Graph) (hmem : ∀ u, rep u ∈ formDomain unitDisk)
    (henergy : ∀ u v, ⟪(rep u).2.1, (rep v).2.1⟫_ℝ + ⟪(rep u).2.2, (rep v).2.2⟫_ℝ =
      (2*Real.pi) * ⟪u, v⟫_ℝ)
    (J : E →L[ℝ] StrongDual ℝ E) (hpair : ∀ u v, J u v = ⟪(rep u).1, (rep v).1⟫_ℝ)
    (e : HilbertBasis ℕ ℝ E) (he : ∀ k, ∃ a : ℝ, rep (e k) = a • B.mode k)
    (b : HilbertBasis I ℝ E) :
    HasSum (fun j => ‖J (b j)‖^2) (∑' k, (2*Real.pi/spectrum k)^2) := by
  let T := InnerProductSpace.continuousLinearMapOfBilin J
  have hnorm (u : E) : ‖T u‖ = ‖J u‖ := (InnerProductSpace.toDual ℝ E).symm.norm_map (J u)
  simp_rw [← hnorm]
  apply sobolev_hasSum_of_weak_modes T e b A B horder
  intro k
  rw [hnorm]
  have hpos : 0 < spectrum k := lt_of_lt_of_le (by positivity) (disk_eigenvalue_lower A B horder k)
  apply SpectralCutoff.eigenfunction_dual_norm J (e.orthonormal.norm_eq_one k) hpos
  intro v
  obtain ⟨a, ha⟩ := he k
  have hw := B.weak k (rep v) (hmem v)
  have hEq : spectrum k * J (e k) v = (2*Real.pi) * ⟪e k, v⟫_ℝ := by
    rw [hpair, ← henergy, ha]
    simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, ← mul_add, hw]
    ring
  field_simp [hpos.ne']
  linarith [hEq]

end
end DiskDet.DomainComparison
