-- Prove2me | Theorems.hex_e6.hex_91.Thm_Loeffen2008_Full_negative_power_density_completely_monotone
-- name    : Loeffen2008.Full.negative_power_density_completely_monotone
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T18:50:36.838712+00:00
-- url     : https://prove2.me/theorems/e6916603-3cd1-510d-915f-133caa046e64
-- title:
--   All-order derivative signs for negative power densities
-- statement:
--   For positive l and alpha, the negative power density l times x to the power minus one minus alpha is smooth and completely monotone on the positive half-line.
-- source:
--   Loeffen (2008), Section 5; direct all-order differentiation of the stable power density.

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
open Set
open scoped Topology
noncomputable section

theorem Loeffen2008.Full.negative_power_density_completely_monotone
    (l α : ℝ) (hl : 0 < l) (hα : 0 < α) :
    ContDiffOn ℝ ⊤ (fun x : ℝ => l * Real.rpow x (-1-α)) (Ioi 0) ∧
    ∀ (n : ℕ) (x : ℝ), 0 < x →
      0 ≤ (-1 : ℝ)^n *
        iteratedDerivWithin n (fun x : ℝ => l * Real.rpow x (-1-α)) (Ioi 0) x := by sorry
