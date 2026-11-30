-- Prove2me | Theorems.hex_fb.hex_bf.Thm_AvramDividend_Classical_avram_a07_discounted_C2_gaussian_cell_vanishing_modulus
-- name    : AvramDividend.Classical.avram_a07_discounted_C2_gaussian_cell_vanishing_modulus
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:26:49.606542+00:00
-- url     : https://prove2.me/theorems/fbbf8727-1169-5f22-a566-e4151d857336
-- title:
--   Discounted C2 Gaussian cell has vanishing first-time and second-space remainder
-- statement:
--   On compact time and spatial bands, the discounted frozen cell minus the centred Gaussian first and second order increments and generator drift has uniform remainder bounded by epsilon times elapsed time plus squared spatial displacement. The discount is an arbitrary globally C2 function.
-- source:
--   A07 local Taylor and discount expansion

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Set Filter
open scoped Topology
noncomputable section

theorem AvramDividend.Classical.avram_a07_discounted_C2_gaussian_cell_vanishing_modulus (v e : ℝ → ℝ) (a b l u T c σ : ℝ)
    (hal : a < l) (hub : u < b) (hT : 0 ≤ T)
    (hv : ContDiffOn ℝ 2 v (Ioo a b)) (he : ContDiff ℝ 2 e) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      ∀ z ∈ Icc l u, ∀ y ∈ Icc l u,
        t-s < δ → |y-z| < δ →
        |e t * v y - e s * v z -
          e s * deriv v z * (y-z-c*(t-s)) -
          e s * (iteratedDeriv 2 v z / 2) *
            ((y-z-c*(t-s))^2 - (t-s)*σ^2) -
          (e s * (c*deriv v z + σ^2/2 * iteratedDeriv 2 v z) +
            deriv e s * v z) * (t-s)| ≤ ε * ((t-s)+(y-z)^2) := by sorry
