import DiskDet.StripArcWeight

/-! Recover the shifted length by weak convergence on the original sample. -/
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped InnerProductSpace NNReal ENNReal
noncomputable section
namespace DiskDet.DiameterGreen
open Semicircle HarmonicMass Sobolev
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "H" => Lp ℝ 2 Pstd
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
variable (A : SmoothBasis) {r : ℝ}

open TripleAction.Palm.MarkLimit
variable (q : ℝ)

open Real UniformEmbedding TripleAction.Strip.Radius.Fixed
variable {a : ℝ}

open scoped BoundedContinuousFunction
local notation "B" => UniformEmbedding.Boundary
local notation "Ω" => FreeSample
local notation "FM" => FiniteMeasure B
local instance : Nonempty B := ⟨pole⟩

theorem squeeze_arc {Z : Type*} [MeasurableSpace Z] [TopologicalSpace Z] [BorelSpace Z]
    {ν ρ : ℕ → FiniteMeasure Z} {μ : FiniteMeasure Z} {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 0))
    (ht : Tendsto ν atTop (𝓝 μ))
    (h : ∀ i, ENNReal.ofReal (exp (-v i)) • (ν i).toMeasure ≤ (ρ i).toMeasure ∧
      (ρ i).toMeasure ≤ ENNReal.ofReal (exp (v i)) • (ν i).toMeasure) :
    Tendsto ρ atTop (𝓝 μ) := by
  apply FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mpr
  intro f
  apply ENNReal.tendsto_coe.mp
  have hi := ENNReal.tendsto_coe.mpr (FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mp ht f)
  simp only [FiniteMeasure.testAgainstNN_coe_eq] at hi ⊢
  have hn := hv.neg
  rw [neg_zero] at hn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (damped_limit hi hn) (damped_limit hi hv)
    (fun i => ?_) (fun i => ?_)
  · have hb := lintegral_mono' (h i).1 (le_refl (fun z => (f z : ℝ≥0∞)))
    rw [lintegral_smul_measure,smul_eq_mul] at hb
    exact hb
  · have hb := lintegral_mono' (h i).2 (le_refl (fun z => (f z : ℝ≥0∞)))
    rw [lintegral_smul_measure,smul_eq_mul] at hb
    exact hb

theorem adjust_length (ha : a ∈ Ioo (0:ℝ) 2) :
    ∀ᵐ ω ∂freeSource, lengthLimit ha (adjust A q ω) = modified q a (lengthLimit ha ω) := by
  let v := fun i : ℕ => (1:ℝ) / (i+1)
  have hp (i) : 0 < v i := by unfold v; positivity
  have hl : Tendsto v atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto v atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hl,Eventually.of_forall hp⟩
  obtain ⟨s,hs,h⟩ := subcritical_arcLength_weak A ha hp ht id strictMono_id
  have hv : Tendsto (fun i => loss a q (v (s i))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (((hl.comp hs.tendsto_atTop).const_mul 4).const_mul
      |q|).const_mul (a/2)
  filter_upwards [h,adjust_push A q h,ae_all_iff.mpr (fun i => arc_bounds A q ha.1 (hp (s i)))]
    with ω h₁ h₂ hb
  exact tendsto_nhds_unique h₂ (squeeze_arc hv (modified_cont q a h₁) hb)

end DiskDet.DiameterGreen
