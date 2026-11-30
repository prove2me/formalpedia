-- Prove2me | Theorems.hex_e5.hex_01.Thm_NUS_Bernoulli_sq_expect_le_expect_sq
-- name    : NUS.Bernoulli.sq_expect_le_expect_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:38:16.616454+00:00
-- url     : https://prove2.me/theorems/e5018f20-2e0b-4f95-9fec-c03696716fcc
-- title:
--   Bernoulli: sq expect le expect sq
-- statement:
--   Jensen/Cauchy–Schwarz for the square under a product-Bernoulli expectation.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L195-L208
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L195-L208

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem NUS.Bernoulli.sq_expect_le_expect_sq {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (F : (ι → Bool) → ℝ) :
    (expect θ F) ^ 2 ≤ expect θ (fun ω => (F ω) ^ 2) := by sorry
