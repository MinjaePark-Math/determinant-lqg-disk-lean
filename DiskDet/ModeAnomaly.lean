import DiskDet.DiskAnomaly
import DiskDet.ModeChange

/-! # The determinant weight on the retained pair

The determinant and three evaluations in Proposition 4.10 are computed on
the smooth disk functions. The zero-extended functions are also identified
with their images in the Sobolev realization of the projections. -/

open MeasureTheory
namespace DiskDet.Sobolev
open ModeChange HarmonicMass
noncomputable section

variable {n k : ℕ}

/-- Extend a finite block by zero to use the sequence cutoff notation. -/
def extendModes (x : Fin k → ℝ) (j : ℕ) : ℝ := if h : j < k then x ⟨j,h⟩ else 0

theorem extendModes_apply (x : Fin k → ℝ) (i : Fin k) : extendModes x i.val = x i :=
  dif_pos i.isLt

theorem firstModes_extend (x : Fin k → ℝ) : SequenceLaw.firstModes k (extendModes x) = x :=
  funext (extendModes_apply x)

theorem boundaryCut_polynomial (x : Fin k → ℝ) :
    boundaryCut k (extendModes x) 0 = polynomial x := by
  funext z
  rw [boundaryCut, Pi.add_apply, add_zero, HarmonicEnergy.polynomial,
    ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [extendModes_apply]; rfl

/-- Equation (mode-weight) at arbitrary finite dimensions. The paper uses
`k = 2*M` and a primitive cube root `ζ`. -/
def modeWeight (B : SmoothBasis) (det : (ℂ → ℝ) → ℝ) (ζ : ℂ) (a b : Charges)
    (Z₀ Z₁ : (Fin k → ℝ) → ℝ) (z : Block n k) : ℝ :=
  let h := boundaryCut k (extendModes z.2) 0
  det (interiorCut B n (extendModes z.1)).val ^ (3 * (b.q^2 - a.q^2)) *
    det h ^ (3 * (b.r^2 - a.r^2)) *
    Real.exp ((speed b.r b.β - speed a.r a.β) * (h 1 + h ζ + h (ζ^2))) *
    (Z₁ z.2 / Z₀ z.2)

/-- Input A identifies the functional expression with the Gaussian
coordinate weight used in the finite-dimensional change of charge. -/
theorem modeWeight_eq (B : SmoothBasis) {det : (ℂ → ℝ) → ℝ} (hdet : PolyakovAlvarez det)
    (ζ : ℂ) (a b : Charges) (Z₀ Z₁ : (Fin k → ℝ) → ℝ) :
    modeWeight (n := n) (k := k) B det ζ a b Z₀ Z₁ = ModeChange.weight ζ a b Z₀ Z₁ := by
  funext z
  unfold modeWeight
  dsimp only
  rw [hdet.bulk, hdet.harmonic, firstModes_extend, firstModes_extend, boundaryCut_polynomial,
    TwoCharge.harmonicDet, zero_div, sub_zero]
  rfl

theorem observe_interiorCut (B : SmoothBasis) (x : Fin n → ℝ) :
    observe (values (interiorCut B n (extendModes x))) =
      ∑ i, x i • bulk B.e i.val := by
  simp only [interiorCut, map_sum, map_smul, extendModes_apply, bulk]

/-- Restrict a continuous function to the disk and extend by zero. -/
def diskL2 : C(ℂ, ℝ) →ₗ[ℝ] Plain where
  toFun f := plane f f.continuous
  map_add' f g := by
    apply Lp.ext
    filter_upwards [plane_ae (⇑(f+g)) (f+g).continuous,
      Lp.coeFn_add (plane f f.continuous) (plane g g.continuous),
      plane_ae f f.continuous, plane_ae g g.continuous] with z h h₁ h₂ h₃
    rw [h, h₁, Pi.add_apply, h₂, h₃]
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · simp only [Set.indicator_of_mem hz, ContinuousMap.add_apply]
    · simp only [Set.indicator_of_notMem hz, zero_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [plane_ae (⇑(c • f)) (c • f).continuous,
      Lp.coeFn_smul c (plane f f.continuous), plane_ae f f.continuous] with z h h₁ h₂
    rw [h, RingHom.id_apply, h₁, Pi.smul_apply, h₂]
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · simp only [Set.indicator_of_mem hz, ContinuousMap.smul_apply]
    · simp only [Set.indicator_of_notMem hz, smul_zero]

private def bulkFunction (B : SmoothBasis) (x : Fin n → ℝ) : C(ℂ, ℝ) :=
  ⟨(interiorCut B n (extendModes x)).val, (smooth _).continuous⟩

private def boundaryFunction (x : Fin k → ℝ) : C(ℂ, ℝ) :=
  ⟨boundaryCut k (extendModes x) 0, (boundaryCut_smooth _ _ _).continuous⟩

private theorem boundaryFunction_eq (x : Fin k → ℝ) :
    boundaryFunction x = ∑ i, x i • (⟨mode i.val, continuous_mode i.val⟩ : C(ℂ, ℝ)) := by
  ext z
  change boundaryCut k (extendModes x) 0 z = _
  rw [boundaryCut_polynomial, ContinuousMap.sum_apply]
  rfl

theorem observe_boundaryCut (x : Fin k → ℝ) :
    observe (plane (boundaryCut k (extendModes x) 0) (boundaryCut_smooth _ _ _).continuous) =
      ∑ i, x i • harmonicImage i.val := by
  change observe (diskL2 (boundaryFunction x)) = _
  rw [boundaryFunction_eq]
  simp only [map_sum, map_smul]
  rfl

/-- The centered smooth field retained by the two cutoffs. -/
def modeSum (B : SmoothBasis) (z : Block n k) : ℂ → ℝ :=
  (interiorCut B n (extendModes z.1)).val + boundaryCut k (extendModes z.2) 0

theorem modeSum_continuous (B : SmoothBasis) (z : Block n k) :
    Continuous (modeSum B z) :=
  (smooth _).continuous.add (boundaryCut_smooth _ _ _).continuous

/-- The finite sums of Sobolev observations are precisely the image of
the smooth function used for the determinant and the marks. -/
theorem observe_modeSum (B : SmoothBasis) (z : Block n k) :
    observe (plane (modeSum B z) (modeSum_continuous B z)) =
      (∑ i, z.1 i • bulk B.e i.val) + ∑ j, z.2 j • harmonicImage j.val := by
  change observe (diskL2 (bulkFunction B z.1 + boundaryFunction z.2)) = _
  rw [map_add, map_add, ← observe_boundaryCut, ← observe_interiorCut, ← plane_values]
  rfl

end
end DiskDet.Sobolev
