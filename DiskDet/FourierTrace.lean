import DiskDet.DomainComparison

/-! Direct trace estimates from a weighted Fourier expansion.
Finite Bessel inequalities suffice. No disk eigenfunctions, enumeration of
eigenvalues, completeness of the orthonormal family, or min–max principle
are needed. -/

open Filter Topology
open scoped InnerProductSpace
namespace DiskDet.FourierTrace

noncomputable section

variable {I K E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Control one Fourier coefficient on a whole orthonormal family by its
pointwise energy bound. The test vector is the finite reconstruction with
these coefficients; continuity of the coefficient functional is unnecessary. -/
theorem coefficient_bound (e : I → E) (he : Orthonormal ℝ e) (c : E →ₗ[ℝ] ℝ)
    {w C : ℝ} (hw : 0 < w) (hC : 0 < C) (hb : ∀ u, w * (c u)^2 ≤ C * ‖u‖^2)
    (s : Finset I) : ∑ j ∈ s, (c (e j))^2 ≤ C / w := by
  let y := ∑ j ∈ s, c (e j) • e j
  let B := ∑ j ∈ s, (c (e j))^2
  have hy : c y = B := by simp [y, B, map_sum, sq]
  have hn : ‖y‖^2 = B := by
    rw [← real_inner_self_eq_norm_sq]
    simpa [y, B, sq] using he.inner_sum (fun j => c (e j)) (fun j => c (e j)) s
  have h := hb y
  rw [hy, hn] at h
  change B ≤ C / w
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hB.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  apply (le_div_iff₀ hw).mpr
  exact le_of_mul_le_mul_right (by nlinarith only [h]) hpos

private theorem weighted_young (C w x y : ℝ) (hw : 0 < w) :
    2 * C * (x * y) ≤ C^2 / w * x^2 + w * y^2 := by
  rw [← sub_le_iff_le_add, div_mul_eq_mul_div, le_div_iff₀ hw]
  nlinarith only [sq_nonneg (C*x - w*y)]

/-- The trace estimate also applies to a family of test vectors `z`
satisfying Parseval only along the chosen pairs. -/
theorem sum_bound (e : I → E) (he : Orthonormal ℝ e) (z : I → E)
    (c : K → E →ₗ[ℝ] ℝ) (w : K → ℝ) (hw : ∀ k, 0 < w k)
    (hs : Summable fun k => 1 / (w k)^2) {C : ℝ} (hC : 0 < C)
    (hp : ∀ j, HasSum (fun k => c k (e j) * c k (z j)) (‖z j‖^2))
    (hb : ∀ u (t : Finset K), (∑ k ∈ t, w k * (c k u)^2) ≤ C * ‖u‖^2)
    (s : Finset I) : (∑ j ∈ s, ‖z j‖^2) ≤ C^2 * (∑' k, 1 / (w k)^2) := by
  have hc (k) : ∑ j ∈ s, (c k (e j))^2 ≤ C / w k :=
    coefficient_bound e he (c k) (hw k) hC (fun u => by simpa using hb u {k}) s
  have hp' : HasSum (fun k => ∑ j ∈ s, c k (e j) * c k (z j)) (∑ j ∈ s, ‖z j‖^2) :=
    hasSum_sum fun j _ => hp j
  have hu : 2*C * (∑ j ∈ s, ‖z j‖^2) ≤
      C^3 * (∑' k, 1 / (w k)^2) + C * (∑ j ∈ s, ‖z j‖^2) := by
    apply le_of_tendsto (hp'.mul_left (2*C))
    refine Eventually.of_forall fun t => ?_
    calc
      _ ≤ ∑ k ∈ t, ∑ j ∈ s, (C^2 / w k * (c k (e j))^2 + w k * (c k (z j))^2) := by
        exact Finset.sum_le_sum fun k _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun j _ => weighted_young _ _ _ _ (hw k)
      _ ≤ _ := by
        simp_rw [Finset.sum_add_distrib]
        apply add_le_add
        · refine le_trans ?_ (mul_le_mul_of_nonneg_left (hs.sum_le_tsum t
            (fun _ _ => by positivity)) (by positivity : 0 ≤ C^3))
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← Finset.mul_sum]
          have h := hw k
          refine (mul_le_mul_of_nonneg_left (hc k) (by positivity : 0 ≤ C^2 / w k)).trans ?_
          exact le_of_eq (by field_simp)
        · rw [Finset.sum_comm, Finset.mul_sum]
          exact Finset.sum_le_sum fun j _ => hb (z j) t
  apply le_of_mul_le_mul_left _ hC
  linarith only [hu]

/-- A weighted Parseval representation makes the associated operator
Hilbert–Schmidt. -/
theorem summable_operator (e : I → E) (he : Orthonormal ℝ e) (T : E →L[ℝ] E)
    (c : K → E →ₗ[ℝ] ℝ) (w : K → ℝ) (hw : ∀ k, 0 < w k)
    (hs : Summable fun k => 1 / (w k)^2) {C : ℝ} (hC : 0 < C)
    (hp : ∀ u v, HasSum (fun k => c k u * c k v) ⟪T u, v⟫_ℝ)
    (hb : ∀ u (s : Finset K), (∑ k ∈ s, w k * (c k u)^2) ≤ C * ‖u‖^2) :
    Summable (fun j => ‖T (e j)‖^2) := by
  refine summable_of_sum_le (fun _ => sq_nonneg _)
    (sum_bound e he (fun j => T (e j)) c w hw hs hC ?_ hb)
  intro j
  simpa only [real_inner_self_eq_norm_sq] using hp (e j) (T (e j))

variable [CompleteSpace E]

/-- The equivalent formulation for an inclusion into the energy dual. -/
theorem summable_dual (e : I → E) (he : Orthonormal ℝ e) (T : E →L[ℝ] StrongDual ℝ E)
    (c : K → E →ₗ[ℝ] ℝ) (w : K → ℝ) (hw : ∀ k, 0 < w k)
    (hs : Summable fun k => 1 / (w k)^2) {C : ℝ} (hC : 0 < C)
    (hp : ∀ u v, HasSum (fun k => c k u * c k v) (T u v))
    (hb : ∀ u (s : Finset K), (∑ k ∈ s, w k * (c k u)^2) ≤ C * ‖u‖^2) :
    Summable (fun j => ‖T (e j)‖^2) := by
  let A := InnerProductSpace.continuousLinearMapOfBilin T
  have hn (u) : ‖A u‖ = ‖T u‖ := (InnerProductSpace.toDual ℝ E).symm.norm_map (T u)
  simp_rw [← hn]
  apply summable_operator e he A c w hw hs hC _ hb
  intro u v
  rw [show ⟪A u, v⟫_ℝ = T u v from InnerProductSpace.continuousLinearMapOfBilin_apply T u v]
  exact hp u v

omit [CompleteSpace E] in
/-- Polarization of a scalar Parseval expansion. -/
theorem paired_parseval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (c : K → E →ₗ[ℝ] ℝ) (J : E →ₗ[ℝ] H)
    (hp : ∀ u, HasSum (fun k => (c k u)^2) (‖J u‖^2)) (u v : E) :
    HasSum (fun k => c k u * c k v) ⟪J u, J v⟫_ℝ := by
  convert ((hp (u+v)).sub (hp (u-v))).mul_left (1/4) using 1
  · ext k
    rw [map_add, map_sub]
    ring
  · rw [map_add, map_sub, norm_add_sq_real, norm_sub_sq_real]
    ring

open DomainComparison

theorem square_summable : Summable (fun k => 1 / (squareFrequency k)^2) := by
  exact (SpectralCutoff.square_reciprocal_sq.mul_left (1 / (Real.pi^2/4)^2)).congr
    (fun k => by rw [one_div_mul_one_div, ← mul_pow]; rfl)

/-- For the actual disk form domain, the square mass Parseval identity and
the upper Bessel inequality for the two derivatives suffice. All quantities
in the argument are evaluated directly on zero-extended graphs. -/
theorem summable_disk_of_bessel
    (c : (ℕ × ℕ) → Graph →ₗ[ℝ] ℝ)
    (hm : ∀ x ∈ formDomain square, HasSum (fun k => (c k x)^2) (mass x))
    (hb : ∀ x ∈ formDomain square, ∀ s : Finset (ℕ × ℕ),
      (∑ k ∈ s, squareFrequency k * (c k x)^2) ≤ energy x)
    (rep : E →ₗ[ℝ] Graph) (hmem : ∀ u, rep u ∈ formDomain unitDisk)
    (henergy : ∀ u, energy (rep u) ≤ (2*Real.pi) * ‖u‖^2)
    (J : E →L[ℝ] StrongDual ℝ E) (hpair : ∀ u v, J u v = ⟪(rep u).1, (rep v).1⟫_ℝ)
    (e : I → E) (he : Orthonormal ℝ e) :
    Summable (fun j => ‖J (e j)‖^2) := by
  have hmem' (u) : rep u ∈ formDomain square := formDomain_mono disk_subset_square (hmem u)
  refine summable_dual e he J (fun k => (c k).comp rep) squareFrequency
    (fun k => by unfold squareFrequency; positivity) square_summable
    (by positivity : 0 < 2*Real.pi) ?_ ?_
  · intro u v
    rw [hpair]
    exact paired_parseval (fun k => (c k).comp rep) ((LinearMap.fst ℝ _ _).comp rep)
      (fun x => hm (rep x) (hmem' x)) u v
  · exact fun u s => (hb (rep u) (hmem' u) s).trans (henergy u)

/-- The two square Parseval identities give the disk inclusion trace in
every orthonormal family with the paper's `1 / (2π)` energy normalization. -/
theorem summable_disk (A : SquareExpansion)
    (rep : E →ₗ[ℝ] Graph) (hmem : ∀ u, rep u ∈ formDomain unitDisk)
    (henergy : ∀ u v, ⟪(rep u).2.1, (rep v).2.1⟫_ℝ + ⟪(rep u).2.2, (rep v).2.2⟫_ℝ =
      (2*Real.pi) * ⟪u, v⟫_ℝ)
    (J : E →L[ℝ] StrongDual ℝ E) (hpair : ∀ u v, J u v = ⟪(rep u).1, (rep v).1⟫_ℝ)
    (e : I → E) (he : Orthonormal ℝ e) :
    Summable (fun j => ‖J (e j)‖^2) := by
  refine summable_disk_of_bessel A.coeff A.mass_sum ?_ rep hmem ?_ J hpair e he
  · intro x hx s
    have h := A.energy_sum x hx
    rw [← h.tsum_eq]
    exact h.summable.sum_le_tsum s (fun _ _ => by unfold squareFrequency; positivity)
  · intro u
    simpa only [energy, real_inner_self_eq_norm_sq] using (henergy u u).le

end
end DiskDet.FourierTrace
