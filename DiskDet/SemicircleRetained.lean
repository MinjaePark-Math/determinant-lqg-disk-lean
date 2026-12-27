import DiskDet.SemicircleShell

/-! # A two-point estimate for the retained semicircle measures -/
open MeasureTheory Real Filter Topology Set
open scoped ENNReal
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.Chart UniformEmbedding
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => FreeSample
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

open Barrier
open scoped InnerProductSpace
local notation "H" => Lp ℝ 2 Pstd
variable (B : SmoothBasis) {a r x y C : ℝ} {k l : ℕ}

theorem wick_three {X Y Z : H} (hx : X ∈ gaussianSpace) (hy : Y ∈ gaussianSpace)
    (hz : Z ∈ gaussianSpace) (a : ℝ) :
    (∫ ω, wickValue a X ω * wickValue a Y ω * wickValue (-a) Z ω ∂Pstd) =
      exp (a^2/4 * (⟪X,Y⟫_ℝ - ⟪X,Z⟫_ℝ - ⟪Y,Z⟫_ℝ)) := by
  have h : (fun ω => wickValue a X ω * wickValue a Y ω * wickValue (-a) Z ω) =ᵐ[Pstd]
      (fun ω => wickValue a (X+Y) ω * wickValue (-a) Z ω * exp (a^2/4 * ⟪X,Y⟫_ℝ)) := by
    filter_upwards [wick_product a X Y] with ω he
    rw [he,mul_right_comm]
  rw [integral_congr_ae h,integral_mul_const,wick_two_weights (gaussianSpace.add_mem hx hy) hz,
    inner_add_left,← exp_add]
  congr 1
  ring

theorem harmonic_three (x y : ℝ) (hr : 0 < r) (a : ℝ) (k : ℕ) :
    (∫ ω, sampleDensity a r (x,ω) * sampleDensity a r (y,ω) * W (-a) k ω (edge x) ∂Pstd) =
    exp (a^2/4 * (harmonicPair r r (x,y) - mixed x r x (R k) - mixed y r x (R k))) := by
  have hz := radial_space x (Rpos k).le (Rlt k)
  have hw : (fun ω => W (-a) k ω (edge x)) =ᵐ[Pstd] wickValue (-a) (radialVector (R k) x) :=
    (radial_density_ae (-a) x (Rpos k) (Rlt k)).symm.trans (wickL2_ae hz _)
  have he := integral_congr_ae (((sampleDensity_ae x hr a).mul (sampleDensity_ae y hr a)).mul hw)
  simp only [Pi.mul_apply] at he
  rw [he,wick_three (mean_mem x hr) (mean_mem y hr) hz,radialVector,
    meanVector_pair x x hr (Rpos k).le (Rlt k),meanVector_pair y x hr (Rpos k).le (Rlt k)]
  rfl

def triple (B : SmoothBasis) (a r x y : ℝ) (k : ℕ) (ω : Ω) :=
  fullDensity B a r (x,ω) * fullDensity B a r (y,ω) * W (-a) k ω.2 (edge x)

theorem full_three (x y : ℝ) (hr : 0 < r) (a : ℝ) (k : ℕ) :
    (∫ ω, triple B a r x y k ω ∂freeSource) =
    exp (a^2/4 * (fullPair hr hr (x,y) - mixed x r x (R k) - mixed y r x (R k))) := by
  let F := fun ω => bulkDensity B a r (x,ω) * bulkDensity B a r (y,ω)
  let G := fun ω => sampleDensity a r (x,ω) * sampleDensity a r (y,ω) * W (-a) k ω (edge x)
  have he : triple B a r x y k = (fun ω => F ω.1 * G ω.2) := by
    funext ω
    simp only [triple,fullDensity,F,G]
    ring
  rw [he,freeSource,integral_prod_mul F G]
  unfold F G
  rw [bulkDensity_pair B x y hr hr,harmonic_three x y hr,exponential,fullPair,← exp_add]
  congr 1
  ring

open scoped Classical in
def retained (B : SmoothBasis) (a b r : ℝ) (l : ℕ) (p : ℝ × Ω) : ℝ≥0∞ :=
  if keep b l p.2.2 (edge p.1) then ENNReal.ofReal (fullDensity B a r p) else 0

theorem retained_meas (hr : 0 < r) (a b : ℝ) (l : ℕ) :
    Measurable (retained B a b r l) := by
  have hs : MeasurableSet {p : (ℕ → ℝ) × Boundary | keep b l p.1 p.2} := by
    simp only [keep,setOf_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le (Xmeas k) measurable_const
  have hm : Measurable (fun p : ℝ × Ω => (p.2.2,edge p.1)) :=
    (measurable_snd.comp measurable_snd).prodMk (edge_cont.measurable.comp measurable_fst)
  exact Measurable.ite (hm hs) (fullDensity_meas B hr a).ennreal_ofReal measurable_const

theorem retained_add (a b r : ℝ) (l : ℕ) (p : ℝ × Ω) :
    retained B a b r l p + discarded B a b r l p = ENNReal.ofReal (fullDensity B a r p) := by
  unfold retained discarded
  split <;> simp

theorem retained_dom (ha : 0 < a) (b r x y : ℝ) (hl : l ≤ k) (ω : Ω) :
    retained B a b r l (x,ω) * retained B a b r l (y,ω) ≤
      ENNReal.ofReal (triple B a r x y k ω * exp ((a/2*b + a^2/4) * scale k)) := by
  unfold retained
  split
  next h =>
    split
    · rw [← ENNReal.ofReal_mul (fullDensity_pos B _ _ _).le,triple,mul_assoc _ (W _ _ _ _),
        Weq,← exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply le_mul_of_one_le_right (mul_pos (fullDensity_pos B _ _ _) (fullDensity_pos B _ _ _)).le
      apply one_le_exp_iff.mpr
      have hx : X k ω.2 (edge x) ≤ b * scale k := h k hl
      linarith only [mul_le_mul_of_nonneg_left hx ha.le]
    · simp
  next => simp

/-- For each subcritical a one can choose b > a with rate a b < 1.
On the shell where the distance or the cutoff radius is comparable to
exp(-scale k), the retained two-point density grows at most at that rate. -/
theorem retained_pair (ha : 0 < a) (b : ℝ) (hr : 0 < r) (hl : l ≤ k)
    (hx : |x| ≤ C) (hy : |y| ≤ C) (hk : r ≤ delta k) (hd : |x-y| ≤ delta k)
    (hs : delta (k+1) ≤ max r |x-y|) :
    (∫⁻ ω, retained B a b r l (x,ω) * retained B a b r l (y,ω) ∂freeSource) ≤
      ENNReal.ofReal (exp (rate a b * scale k +
        a^2/4 * (6 + 4*C + traceConst^2 + 4*log 5))) := by
  apply le_trans (lintegral_mono (retained_dom B ha b r x y hl))
  let d := exp ((a/2*b + a^2/4) * scale k)
  have hi : Integrable (triple B a r x y k) freeSource :=
    Integrable.of_integral_ne_zero ((full_three B x y hr a k).trans_ne (exp_ne_zero _))
  have hp (ω : Ω) : 0 ≤ triple B a r x y k ω * d :=
    (mul_pos (mul_pos (mul_pos (fullDensity_pos B _ _ _) (fullDensity_pos B _ _ _))
      (Wpos _ _ _ _)) (exp_pos _)).le
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.mul_const d) (ae_of_all _ hp),
    integral_mul_const,full_three B x y hr]
  unfold d rate
  rw [← exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  have hc : 0 ≤ a^2/4 := by positivity
  have hd' : |y-x| ≤ delta k := by rwa [abs_sub_comm]
  have hx' : |x-x| ≤ delta k := by simpa using (delta_pos k).le
  linarith only [mul_le_mul_of_nonneg_left (mixed_lower hr hk hd') hc,
    mul_le_mul_of_nonneg_left (mixed_lower hr hk hx') hc,
    mul_le_mul_of_nonneg_left (pair_shell_upper hr hk hx hy hs) hc]

end DiskDet.Semicircle
end
