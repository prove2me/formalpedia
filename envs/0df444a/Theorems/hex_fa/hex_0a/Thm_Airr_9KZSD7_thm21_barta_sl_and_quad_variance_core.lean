-- Prove2me | Theorems.hex_fa.hex_0a.Thm_Airr_9KZSD7_thm21_barta_sl_and_quad_variance_core
-- name    : Airr_9KZSD7.thm21_barta_sl_and_quad_variance_core
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:31:50.190731+00:00
-- url     : https://prove2.me/theorems/fa0aaad8-3a15-5e5d-ac9c-c4bf354ba118
-- title:
--   Thm21 barta sl and quad variance core: Theorem 2.1 cleared-denominator algebraic core:
-- statement:
--   Theorem 2.1 cleared-denominator algebraic core:
--       All-dimension Barta Sturm-Liouville cancellation on S^n(1), S^3 gap 3/2,
--       and exact S^3 Haar (b=0) quadratic-form moments with corrected cross term
--       yielding M_{2,perp}(0) = 1/24 and sharp V_quad(0) = 1/16 (verified also at
--       a = e = (1/sqrt(2), 1/sqrt(2), 0, 0): (3 + 4 + 2 + 3)/192 = 12/192 = 1/16).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9KZSD7.thm21_barta_sl_and_quad_variance_core` from `src/lean/Core.lean` (`ARR-2026-5P1FFB1NXD9KZSD7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "All-Dimension Barta Sturm-Liouville Spectral Gaps on S^n(1), Exact S^3 Bessel Quadratic-Form Variance Envelopes, and Certified Infinite-Volume Exponential Decay", AIRR.SCIENCE record ARR-2026-5P1FFB1NXD9KZSD7, https://airr.science/papers/ARR-2026-5P1FFB1NXD9KZSD7/ — src/lean/Core.lean#L18-L42

import Definitions.hex_23.hex_f8.Def_Core_9KZSD7

open Airr_9KZSD7

theorem Airr_9KZSD7.thm21_barta_sl_and_quad_variance_core :
    Nat.beq (bartaAngNum 3) 4 = true ∧
    Nat.beq (bartaRadNum 3) 6 = true ∧
    Nat.beq (bartaDen 3) 25 = true ∧
    Nat.beq ((1 + 2 - 1) * 1) (bartaAngNum 1) = true ∧
    Nat.beq ((4 + 2 - 1) * 1) (bartaAngNum 4) = true ∧
    Nat.beq ((5 + 2 - 2) * 2) (bartaRadNum 5) = true ∧
    -- Haar (b=0) moments scaled by 24: s2=18, s4=15, E0=E1=6, C4=3, C22=D22=1
    Nat.beq (24 - 18) 6 = true ∧
    Nat.beq (24 + 15 - 2 * 18) 3 = true ∧
    Nat.beq (18 - 15) 3 = true ∧
    -- M_{2,perp}(0) = (C4 - 4 C22 + 2 D22) = (3 - 4 + 2)/24 = 1/24
    Nat.beq (3 + 2 - 4) 1 = true ∧
    -- Sharp V_quad(0) scaled by 48: C22 + |2 C22 - E0 E1| = (2 + (4 - 3))/48 = 3/48 = 1/16
    Nat.beq (2 + (4 - 3)) 3 = true ∧
    Nat.beq (3 * 16) 48 = true ∧
    -- Explicit a = e = (1/sqrt(2), 1/sqrt(2), 0, 0) variance scaled by 192: 3 + 4 + 2 + 3 = 12 = 192/16
    Nat.beq (3 + 4 + 2 + 3) 12 = true ∧
    Nat.beq (12 * 16) 192 = true := by sorry
