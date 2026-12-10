-- Prove2me | Theorems.hex_ec.hex_29.Thm_Mata2024_Bridges_payoffClipGlobalLipschitz
-- name    : Mata2024.Bridges.payoffClipGlobalLipschitz
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:57:35.270208+00:00
-- url     : https://prove2.me/theorems/ec298d50-f301-522d-96e2-029721a9b84c
-- title:
--   PayoffClipGlobalLipschitz
-- statement:
--   Exact checked support for the starting-reserve derivative in Lemma 3.3.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem Mata2024.Bridges.payoffClipGlobalLipschitz (w : ℝ→ℝ) (C : ℝ) (hC : 0≤C)
    (hB : ∀ x ≥ 0, ∀ y ≥ x, 0≤w y-w x ∧ w y-w x≤C*(y-x)) :
    ∀ x y, |w (max 0 x)-w (max 0 y)|≤C*|x-y| := by sorry
