import DiskDet.DiskFields

/-! # Deterministic readout of the three disk coordinates

Only ordinary convergence of the bulk partial sums and summability of
the harmonic series in area L² are used here. The result applies sample
by sample under any law with these convergence properties.
-/

open Filter Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000

noncomputable section
namespace DiskDet.Sobolev
open Readout HarmonicMass FixedBoundary

private theorem read_partial {v : ℕ → H0} {x : ℕ → ℝ} {g : H0}
    (h : Tendsto (fun n => partialSum v n x) atTop (𝓝 g))
    (p : H0 →L[ℝ] ℝ) (i : ℕ) (hp : ∀ j, p (v j) = if i = j then 1 else 0) :
    p g = x i := by
  apply tendsto_nhds_unique (p.continuous.continuousAt.tendsto.comp h)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with n hn
  simp [partialSum, map_sum, hp, mul_ite, hn]

private theorem read_zero {v : ℕ → H0} {x : ℕ → ℝ} {g : H0}
    (h : Tendsto (fun n => partialSum v n x) atTop (𝓝 g))
    (p : H0 →L[ℝ] ℝ) (hp : ∀ j, p (v j) = 0) : p g = 0 := by
  apply tendsto_nhds_unique (p.continuous.continuousAt.tendsto.comp h)
  apply tendsto_const_nhds.congr'
  exact Eventually.of_forall fun n => by simp [partialSum, map_sum, hp]

/-- Read the two mode sequences and the additive constant exactly from
a convergent series, with no probabilistic assumption on either sequence. -/
theorem coordinates_series (B : SmoothBasis) (x y : ℕ → ℝ) (c : ℝ)
    (hx : Tendsto (fun n => partialSum (bulk B.e) n x) atTop (𝓝 (Readout.field id (bulk B.e) x)))
    (hy : Summable (fun j => y j • planeMode j)) :
    coordinates B (Readout.field id (bulk B.e) x +
      observe (∑' j, y j • planeMode j) + c • oneImage) = ((x, y), c) := by
  let p := probes B.e B.ortho
  let G := Readout.field id (bulk B.e) x
  let H := observe (∑' j, y j • planeMode j)
  have ht : Tendsto (fun n => partialSum harmonicImage n y) atTop (𝓝 H) := by
    have h := hy.hasSum.mapL observe
    simp only [map_smul] at h
    exact h.tendsto_sum_nat
  have hB : coefficients p.bulk (G + H + c • oneImage) = x := by
    funext i
    have hb := read_partial hx (p.bulk i) i (p.bulk_v i)
    have hh := read_zero ht (p.bulk i) (p.bulk_w i)
    simp only [coefficients, map_add, map_smul, hh, p.bulk_c, smul_zero, add_zero]
    exact hb
  have hH : coefficients p.harmonic (H + c • oneImage) = y := by
    funext i
    simp only [coefficients, map_add, map_smul, p.harmonic_c, smul_zero, add_zero]
    exact read_partial ht (p.harmonic i) i (p.harmonic_w i)
  have hC : p.constant H = 0 := read_zero ht p.constant p.constant_w
  have he : G + H + c • oneImage - G = H + c • oneImage := by abel
  change TwoCharge.decode p (G + H + c • oneImage) = _
  simp only [TwoCharge.decode, hB, ← show G = Readout.field id (bulk B.e) x from rfl,
    he, hH, map_add, map_smul, hC, p.constant_c, zero_add, smul_eq_mul, mul_one]

end DiskDet.Sobolev
