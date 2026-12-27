import DiskDet.FullFieldSingularity
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# A concrete infinite-dimensional realization of the hypotheses

Use the orthonormal sequence of coordinate variables in the real probability
L² space of a countable standard Gaussian product. Reserve coordinate zero
for the constant direction, split the remaining coordinates into two infinite
blocks and damp each block geometrically. This tests consistency of the whole
Hilbert-series theorem. It does not identify the space with a Sobolev disk.
-/

open Filter MeasureTheory Topology
open scoped InnerProductSpace BoundedContinuousFunction

namespace DiskDet.ProbeExample
open TwoCharge
noncomputable section

abbrev Space := Lp ℝ 2 (Loops.coordinateLaw 1)

local instance : MeasurableSpace Space := borel Space
local instance : BorelSpace Space := ⟨rfl⟩
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

local notation "u" => GaussianSeries.coord

def c : Space := u 0

def bulk (j : ℕ) : Space := (1/2 : ℝ)^j • u (2*j + 1)

def harmonic (j : ℕ) : Space := (1/2 : ℝ)^j • u (2*j + 2)

private theorem damping (i : ℕ → ℕ) :
    Summable fun j => ‖(1/2 : ℝ)^j • u (i j)‖ ^ 2 := by
  have hs := summable_geometric_of_lt_one (r := ((1/2 : ℝ)^2)) (by norm_num) (by norm_num)
  simpa only [norm_smul, GaussianSeries.coord_orthonormal.1, mul_one, Real.norm_eq_abs, sq_abs,
    ← pow_mul, Nat.mul_comm 2] using hs

theorem summable_bulk : Summable fun j => ‖bulk j‖ ^ 2 := damping (fun j => 2*j+1)

theorem summable_harmonic : Summable fun j => ‖harmonic j‖ ^ 2 := damping (fun j => 2*j+2)

private theorem orth (i j : ℕ) : ⟪u i, u j⟫_ℝ = if i = j then 1 else 0 :=
  (orthonormal_iff_ite.mp GaussianSeries.coord_orthonormal) i j

def probes : Probes bulk harmonic c where
  bulk i := ((1/2 : ℝ)^i)⁻¹ • innerSL ℝ (u (2*i+1))
  harmonic i := ((1/2 : ℝ)^i)⁻¹ • innerSL ℝ (u (2*i+2))
  constant := innerSL ℝ (u 0)
  bulk_v i j := by
    by_cases h : i = j
    · subst j
      simp [bulk, orth, mul_comm]
    · simp [bulk, orth, h]
  bulk_w i j := by
    simp [harmonic, orth]
    omega
  bulk_c i := by simp [c, orth]
  harmonic_w i j := by
    by_cases h : i = j
    · subst j
      simp [harmonic, orth, mul_comm]
    · simp [harmonic, orth, h]
  harmonic_c i := by simp [c, orth]
  constant_w j := by simp [harmonic, orth]
  constant_c := by simp [c, orth]

open SequenceLaw

/-- Every conclusion of the two-charge theorem holds in this explicit realization
without a biorthogonality, reconstruction, or summability hypothesis. -/
theorem example_weighting {p q b d : ℝ} (hp : 0 < p) (hq : 0 < q) (hb : 0 < b) (hd : 0 < d) :
    (∀ n m, (weighted probes n m p q b d).map (retained n m ∘ decode probes) =
      (liouville bulk harmonic c q d).map (retained n m ∘ decode probes)) ∧
    (∀ n m, (weighted probes n m p q b d).map (Prod.map (addBlocks bulk harmonic) id ∘
      decode probes) = (centered bulk harmonic (mixed n p q)
        (mixed (2*m) b d)).toMeasure.prod (constantLaw d)) ∧
    Tendsto (fun i : ℕ × ℕ => centered bulk harmonic (mixed i.1 p q) (mixed (2*i.2) b d)) atTop
      (𝓝 (centered bulk harmonic (source q) (source d))) ∧
    ∀ F : Space →ᵇ ℝ, Bornology.IsBounded (Function.support F) →
      Tendsto (fun i : ℕ × ℕ => ∫ y, F y ∂weighted probes i.1 i.2 p q b d) atTop
        (𝓝 (∫ y, F y ∂liouville bulk harmonic c q d)) :=
  determinant_weighting probes summable_bulk summable_harmonic hp hq hb hd
    (N := Prod.fst) (M := Prod.snd)
    (tendsto_atTop.mpr fun n => (eventually_ge_atTop (n, n)).mono fun _ h => h.1)
    (tendsto_atTop.mpr fun n => (eventually_ge_atTop (n, n)).mono fun _ h => h.2)

/-- The change cannot be effected by a single limiting density. -/
theorem example_singular {p q b d : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hb : 0 < b) (hd : 0 < d) (hne : p ≠ q ∨ b ≠ d) :
    (liouville bulk harmonic c p b).MutuallySingular (liouville bulk harmonic c q d) :=
  observed_mutuallySingular probes summable_bulk summable_harmonic hp hq hb hd hne

/-- Neither of the mutually singular laws can be the zero measure. -/
theorem infinite_mass (p b : ℝ) : liouville bulk harmonic c p b Set.univ = ⊤ := by
  have hmass : constantLaw b (Set.Iic 0) = ⊤ := by
    rw [constantLaw, withDensity_apply _ measurableSet_Iic]
    apply top_unique
    calc
      ⊤ = ∫⁻ _ : ℝ in Set.Iic 0, (1 : ENNReal) := by simp
      _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
        have ht' : t ≤ 0 := ht
        exact (ENNReal.one_le_ofReal.mpr
          (Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos
            (neg_nonpos.mpr (sq_nonneg b)) ht')))
  have htop : constantLaw b Set.univ = ⊤ :=
    top_unique (hmass.symm.le.trans (measure_mono (Set.subset_univ _)))
  rw [liouville, Measure.map_apply (measurable_realize bulk harmonic c) MeasurableSet.univ,
    Set.preimage_univ, reference, ← Set.univ_prod_univ, Measure.prod_prod,
    measure_univ, one_mul, htop]

end
end DiskDet.ProbeExample
