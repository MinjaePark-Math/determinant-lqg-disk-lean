import DiskDet.SemicircleInsert
import DiskDet.SemicircleBand

/-! # Exact shift of every barrier observation in the two-radius moment -/
open MeasureTheory Filter Topology Set Real
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Semicircle
open HarmonicMass Sobolev Sobolev.Chart UniformEmbedding Barrier
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 110000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "H" => Lp ℝ 2 Pstd
local notation "Seq" => ℕ → ℝ
local notation "J" => Bool × ℕ
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

variable {r s : ℝ}

def along (x y : ℝ) (i : Bool) := if i then x else y

def raySamples (x y : ℝ) (ω : Seq) (p : J) := X p.2 ω (edge (along x y p.1))
def rayVectors (x y : ℝ) (p : J) := radialVector (R p.2) (along x y p.1)

theorem raySamples_meas (x y : ℝ) : Measurable (raySamples x y) :=
  measurable_pi_lambda _ fun p => slice (Xmeas p.2) _

theorem rayVectors_mem (x y : ℝ) (p : J) : rayVectors x y p ∈ gaussianSpace :=
  radial_space _ (Rpos _).le (Rlt _)

theorem raySamples_ae (x y : ℝ) :
    raySamples x y =ᵐ[Pstd] observations (rayVectors x y) := by
  have he (p : J) : ∀ᵐ ω ∂Pstd, raySamples x y ω p = observations (rayVectors x y) ω p := by
    let u := along x y p.1
    have hz : ‖(R p.2:ℂ) * chart u‖ < 1 := by
      rw [radial_norm u (Rpos _).le]
      exact Rlt _
    filter_upwards [field_ae_pointL2 hz,clean_ae] with ω h hc
    rw [raySamples,X,Sobolev.Chart.fourier,hc,radialPoint_eq (Rpos _) (Rlt _)]
    exact h
  filter_upwards [ae_all_iff.mpr he] with ω h
  exact funext h

def rayDrift (a x y r s : ℝ) (p : J) :=
  a/2 * (mixed x r (along x y p.1) (R p.2) + mixed y s (along x y p.1) (R p.2))

theorem rayDrift_exact (a x y : ℝ) (hr : 0 < r) (hs : 0 < s) :
    (a/2) • response (rayVectors x y) (meanVector x r + meanVector y s) =
      rayDrift a x y r s := by
  funext p
  rw [Pi.smul_apply,smul_eq_mul,response,real_inner_comm,inner_add_left,
    rayVectors,radialVector,meanVector_pair _ _ hr (Rpos _).le (Rlt _),
    meanVector_pair _ _ hs (Rpos _).le (Rlt _)]
  rfl

def harmonicCheck (a b x y r s : ℝ) (l : ℕ) (ω : Seq) :=
  ENNReal.ofReal (sampleDensity a r (x,ω) * sampleDensity a s (y,ω)) *
    checkBoth b l (raySamples x y ω)

def passMass (a b x y r s : ℝ) (l : ℕ) :=
  ∫⁻ ω, checkBoth b l (raySamples x y ω + rayDrift a x y r s) ∂Pstd

theorem harmonicCheck_integral (a b x y : ℝ) (hr : 0 < r) (hs : 0 < s) (l : ℕ) :
    (∫⁻ ω, harmonicCheck a b x y r s l ω ∂Pstd) =
      ENNReal.ofReal (exponential a (harmonicPair r s) (x,y)) * passMass a b x y r s l := by
  have he := observations_two (rayVectors_mem x y) (mean_mem x hr) (mean_mem y hs) a
    (check_meas b l)
  rw [rayDrift_exact a x y hr hs] at he
  refine Eq.trans ?_ (he.trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [raySamples_ae x y,sampleDensity_ae x hr a,sampleDensity_ae y hs a] with ω h hx hy
    rw [harmonicCheck,h,hx,hy]
  · congr 1
    apply lintegral_congr_ae
    filter_upwards [raySamples_ae x y] with ω h
    rw [h]

end DiskDet.Semicircle
end
