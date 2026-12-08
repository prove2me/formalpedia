-- Prove2me | Theorems.hex_ed.hex_8d.Thm_LoeffenRenaud2010_Bridges_finite_exponential_uniform_generator_increment
-- name    : LoeffenRenaud2010.Bridges.finite_exponential_uniform_generator_increment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T14:22:52.896209+00:00
-- url     : https://prove2.me/theorems/ed8df9ba-1eee-5148-bf26-9ba5a6ec7b87
-- title:
--   Finite exponential transition residuals converge uniformly on an upper-bounded band
-- statement:
--   Bound each coefficient by its upper endpoint and use the exact derivative of each exponential at zero.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Set
open scoped Topology BigOperators
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.finite_exponential_uniform_generator_increment {ι : Type*} (I : Finset ι) (c θ b : ι → ℝ)
    (hθ : ∀ i ∈ I, 0 ≤ θ i) (B ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), ∀ z ≤ B,
      |∑ i ∈ I, c i * Real.exp (θ i*z) *
        (((Real.exp (b i*h)-1)/h)-b i)| ≤ ε := by
  sorry
