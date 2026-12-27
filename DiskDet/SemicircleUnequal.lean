import DiskDet.SemicircleRetained

/-! # Retained correlations at unequal semicircle radii -/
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
variable (B : SmoothBasis) {a r s x y C : ℝ} {k l : ℕ}

theorem two_shell_upper (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ r) (hk : r ≤ delta k)
    (hx : |x| ≤ C) (hy : |y| ≤ C) (hd : delta (k+1) ≤ max r |x-y|) :
    fullPair hr hs (x,y) ≤ 2 * scale k + (6 + 4*C + traceConst^2) := by
  have he := (log_le_log (delta_pos _) hd).trans (avg_trunc_lower x y hr hs)
  rw [delta,log_exp,show scale (k+1) = scale k + 1 by simp [scale]] at he
  have hp := harmonic_upper x y hr hs
  rw [paired_eq correction_cont x r y hs] at hp
  have h := (le_abs_self _).trans (dirPair_bound hr hs (x,y))
  rw [fullPair]
  linarith only [h,he,hp,correction_bound hx,correction_bound hy,
    le_of_abs_le (correction_error x hr),le_of_abs_le (correction_error y hs),hsr,hk,delta_lt k]

theorem harmonic_two_three (x y : ℝ) (hr : 0 < r) (hs : 0 < s) (a : ℝ) (k : ℕ) :
    (∫ ω, sampleDensity a r (x,ω) * sampleDensity a s (y,ω) * W (-a) k ω (edge x) ∂Pstd) =
    exp (a^2/4 * (harmonicPair r s (x,y) - mixed x r x (R k) - mixed y s x (R k))) := by
  have hz := radial_space x (Rpos k).le (Rlt k)
  have hw : (fun ω => W (-a) k ω (edge x)) =ᵐ[Pstd] wickValue (-a) (radialVector (R k) x) :=
    (radial_density_ae (-a) x (Rpos k) (Rlt k)).symm.trans (wickL2_ae hz _)
  have he := integral_congr_ae (((sampleDensity_ae x hr a).mul (sampleDensity_ae y hs a)).mul hw)
  simp only [Pi.mul_apply] at he
  rw [he,wick_three (mean_mem x hr) (mean_mem y hs) hz,radialVector,
    meanVector_pair x x hr (Rpos k).le (Rlt k),meanVector_pair y x hs (Rpos k).le (Rlt k)]
  rfl

def tripleTwo (B : SmoothBasis) (a r s x y : ℝ) (k : ℕ) (ω : Ω) :=
  fullDensity B a r (x,ω) * fullDensity B a s (y,ω) * W (-a) k ω.2 (edge x)

theorem full_two_three (x y : ℝ) (hr : 0 < r) (hs : 0 < s) (a : ℝ) (k : ℕ) :
    (∫ ω, tripleTwo B a r s x y k ω ∂freeSource) =
    exp (a^2/4 * (fullPair hr hs (x,y) - mixed x r x (R k) - mixed y s x (R k))) := by
  let F := fun ω => bulkDensity B a r (x,ω) * bulkDensity B a s (y,ω)
  let G := fun ω => sampleDensity a r (x,ω) * sampleDensity a s (y,ω) * W (-a) k ω (edge x)
  have he : tripleTwo B a r s x y k = (fun ω => F ω.1 * G ω.2) := by
    funext ω
    simp only [tripleTwo,fullDensity,F,G]
    ring
  rw [he,freeSource,integral_prod_mul F G]
  unfold F G
  rw [bulkDensity_pair B x y hr hs,harmonic_two_three x y hr hs,exponential,fullPair,← exp_add]
  congr 1
  ring

theorem retained_two_dom (ha : 0 < a) (b r s x y : ℝ) (hl : l ≤ k) (ω : Ω) :
    retained B a b r l (x,ω) * retained B a b s l (y,ω) ≤
      ENNReal.ofReal (tripleTwo B a r s x y k ω * exp ((a/2*b + a^2/4) * scale k)) := by
  unfold retained
  split
  next h =>
    split
    · rw [← ENNReal.ofReal_mul (fullDensity_pos B _ _ _).le,tripleTwo,mul_assoc _ (W _ _ _ _),
        Weq,← exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply le_mul_of_one_le_right (mul_pos (fullDensity_pos B _ _ _) (fullDensity_pos B _ _ _)).le
      apply one_le_exp_iff.mpr
      have hx : X k ω.2 (edge x) ≤ b * scale k := h k hl
      linarith only [mul_le_mul_of_nonneg_left hx ha.le]
    · simp
  next => simp

/-- Taking the larger radius first allows a single radial barrier to control both factors. -/
theorem retained_two_shell (ha : 0 < a) (b : ℝ) (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ r) (hl : l ≤ k)
    (hx : |x| ≤ C) (hy : |y| ≤ C) (hk : r ≤ delta k) (hd : |x-y| ≤ delta k)
    (hshell : delta (k+1) ≤ max r |x-y|) :
    (∫⁻ ω, retained B a b r l (x,ω) * retained B a b s l (y,ω) ∂freeSource) ≤
      ENNReal.ofReal (exp (rate a b * scale k +
        a^2/4 * (6 + 4*C + traceConst^2 + 4*log 5))) := by
  apply le_trans (lintegral_mono (retained_two_dom B ha b r s x y hl))
  let d := exp ((a/2*b + a^2/4) * scale k)
  have hi : Integrable (tripleTwo B a r s x y k) freeSource :=
    Integrable.of_integral_ne_zero ((full_two_three B x y hr hs a k).trans_ne (exp_ne_zero _))
  have hp (ω : Ω) : 0 ≤ tripleTwo B a r s x y k ω * d :=
    (mul_pos (mul_pos (mul_pos (fullDensity_pos B _ _ _) (fullDensity_pos B _ _ _))
      (Wpos _ _ _ _)) (exp_pos _)).le
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.mul_const d) (ae_of_all _ hp),
    integral_mul_const,full_two_three B x y hr hs]
  unfold d rate
  rw [← exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  have hc : 0 ≤ a^2/4 := by positivity
  have hd' : |y-x| ≤ delta k := by rwa [abs_sub_comm]
  have hx' : |x-x| ≤ delta k := by simpa using (delta_pos k).le
  linarith only [mul_le_mul_of_nonneg_left (mixed_lower hs (hsr.trans hk) hd') hc,
    mul_le_mul_of_nonneg_left (mixed_lower hr hk hx') hc,
    mul_le_mul_of_nonneg_left (two_shell_upper hr hs hsr hk hx hy hshell) hc]

end DiskDet.Semicircle
end
