import DiskDet.RetainedBound

/-! # A single mode acts continuously on field and unit perimeter -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
noncomputable section
namespace DiskDet.Sobolev.Change

open ModeChange ModeChange.TranslationTail Chart.Barrier
open Chart.Barrier.Shift
attribute [local instance] boundarySecondCountable boundaryBorel

namespace Retained
open SequenceLaw Gaussian Translation

variable {a b : Charges} {P Q : Measure State} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ζ : ℂ} {r t : ℝ} (d : Admissible P a ζ r) (e : Admissible Q b ζ t) {m n : ℕ}

open Forecast HarmonicMass

def vector (m : ℕ) (τ : ℝ) := firstModes (2*m) (single 0 τ)

theorem vector_neg (m : ℕ) (τ : ℝ) : vector m (-τ) = -(vector m τ) := by
  funext j
  simp [vector,firstModes,single]
  split <;> simp

theorem vector_extend (hm : 0 < 2*m) (τ : ℝ) :
    TranslationTail.extend (vector m τ) = single 0 τ := by
  funext j
  by_cases h : j < 2*m
  · simp [TranslationTail.extend,h,vector,firstModes]
  · simp [TranslationTail.extend,h,single,show j ≠ 0 by omega]

theorem vector_energy (hm : 0 < 2*m) (τ : ℝ) :
    Gaussian.energy (vector m τ) = τ^2 := by
  change (∑ i : Fin (2*m), single 0 τ i.val ^ 2) = τ^2
  rw [Fin.sum_univ_eq_sum_range (fun i => single 0 τ i ^ 2)]
  simp [single,hm]

theorem same_lower (a b : Charges) (r t : ℝ) (hm : 0 < 2*m) (τ : ℝ) :
    lower a b r t (vector m τ) = lower a b r t (vector 1 τ) := by
  have h1 : 0 < 2*(1:ℕ) := by decide
  have he : boundaryPolynomial (vector m τ) = boundaryPolynomial (vector 1 τ) := by
    ext z
    change polynomial (firstModes (2*m) (single 0 τ)) z.val =
      polynomial (firstModes (2*1) (single 0 τ)) z.val
    rw [← poly_finite,← poly_finite,poly_single hm,poly_single h1]
  rw [lower,lower,vector_energy hm,vector_energy h1]
  simp only [cost,boundaryNorm,he]

def turn (s τ : ℝ) (p : Output) : Output :=
  (p.1 + observe (τ • planeMode 0), TranslationTail.tilted 1 (single 0 τ) s (0,p.2))

theorem turn_cont (s τ : ℝ) : Continuous (turn s τ) := by
  have hf : Continuous (fun p : Output => p.1 + observe (τ • planeMode 0)) :=
    continuous_fst.add continuous_const
  have hg : Continuous (fun p : Output => (s,((0 : Seq),p.2))) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_snd)
  have hc := (continuous_tilted 1 (single 0 τ)).comp hg
  have hd := hf.prodMk hc
  exact hd

theorem length_shift (s : ℝ) (hm : 0 < 2*m) (τ : ℝ) (w : State) :
    unitLength s m (TranslationTail.extend (vector m τ)) w =
      unitLength s 1 (single 0 τ) (0,w.2) := by
  rw [vector_extend hm]
  have he : weighted s m (single 0 τ) w = weighted s 1 (single 0 τ) (0,w.2) := by
    rw [weighted_apply,weighted_apply,poly_single hm,poly_single (by decide : 0 < 2*(1:ℕ))]
    rfl
  apply Subtype.ext
  simp only [unitLength,he]

theorem field_shift (s : ℝ) (hm : 0 < 2*m) (τ : ℝ) (w : State)
    (h : HasSum (fun j => w.1 j • planeMode j) (Readout.field id planeMode w.1)) :
    Readout.field id planeMode (TranslationTail.translate s m (TranslationTail.extend (vector m τ)) w).1 =
      Readout.field id planeMode w.1 + τ • planeMode 0 := by
  have hh : HasSum (fun i : ℕ => if i = 0 then τ • planeMode 0 else 0) (τ • planeMode 0) :=
    hasSum_ite_eq 0 _
  have he : (fun i => (TranslationTail.translate s m (TranslationTail.extend (vector m τ)) w).1 i • planeMode i) =
      fun i => w.1 i • planeMode i + (if i = 0 then τ • planeMode 0 else 0) := by
    funext i
    by_cases hi : i = 0
    · subst i
      simp [vector_extend hm,TranslationTail.translate,single,hm,add_smul]
    · simp [vector_extend hm,TranslationTail.translate,single,hi]
  have h' := h.add hh
  rw [← he] at h'
  exact h'.tendsto_sum_nat.limUnder_eq

theorem turn_retain (B : SmoothBasis) (hm : 0 < 2*m) (τ : ℝ) :
    retain B ∘ (harmonicHead d m).T (vector m τ) =ᵐ[sampleLaw a.q P]
      turn (rate a) τ ∘ retain B := by
  unfold sampleLaw
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae d.converges] with z hz
  apply Prod.ext
  · change Readout.field id (bulk B.e) z.1 + observe (Readout.field id planeMode
      (TranslationTail.translate (rate a) m (TranslationTail.extend (vector m τ)) z.2).1) =
      centeredSample B z + observe (τ • planeMode 0)
    rw [field_shift _ hm _ _ hz,map_add,← add_assoc]
    rfl
  · exact length_shift (rate a) hm τ z.2

end Retained

end DiskDet.Sobolev.Change

