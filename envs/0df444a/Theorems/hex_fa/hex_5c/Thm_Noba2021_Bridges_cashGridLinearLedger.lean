-- Prove2me | Theorems.hex_fa.hex_5c.Thm_Noba2021_Bridges_cashGridLinearLedger
-- name    : Noba2021.Bridges.cashGridLinearLedger
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:29:30.198213+00:00
-- url     : https://prove2.me/theorems/fa5c52fc-cede-506c-9d21-d61887f4c4de
-- title:
--   Telescoping grid cash estimate
-- statement:
--   The bounded potential and stepwise error bound give a linear bound for expected cash.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Mathlib
set_option autoImplicit false

theorem Noba2021.Bridges.cashGridLinearLedger (A f : ℕ → ℝ) (a x C D : ℝ)
    (h₀ : A 0 ≤ |x|) (hf₀ : 0 ≤ f 0) (hf : ∀ i, f i ≤ a^2/4)
    (h : ∀ i, a*(A (i+1)-A i) ≤ f (i+1)-f i + C+D)
    (ha : 0 < a) :
    ∀ i, A i ≤ |x|+a/4+(i:ℝ)*(C+D)/a := by sorry
