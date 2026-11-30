-- Prove2me | Theorems.hex_e4.hex_3e.Thm_iSup_min_nat
-- name    : iSup_min_nat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:14:49.034507+00:00
-- url     : https://prove2.me/theorems/e43eb3f3-223d-59a9-a328-573a85a0cdcb
-- title:
--   i Sup min nat: i Sup min nat
-- statement:
--   The i Sup min nat construction uses the i Sup min nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hojonathanho/isoperimetric/blob/29768f8beeaf17295cdf3853d37da35d7e2b0a5f/Isoperimetric/Basic.lean#L35-L39
-- source:
--   https://github.com/hojonathanho/isoperimetric/blob/29768f8beeaf17295cdf3853d37da35d7e2b0a5f/Isoperimetric/Basic.lean#L35-L39

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Definitions.hex_a7.hex_50.Def_Isoperimetric_Basic
set_option autoImplicit false

theorem iSup_min_nat (a : ENNReal) : ⨆ (n : ℕ), min a n = a := by sorry
