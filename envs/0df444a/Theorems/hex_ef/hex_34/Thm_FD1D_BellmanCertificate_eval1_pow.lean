-- Prove2me | Theorems.hex_ef.hex_34.Thm_FD1D_BellmanCertificate_eval1_pow
-- name    : FD1D.BellmanCertificate.eval1_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:01:03.778892+00:00
-- url     : https://prove2.me/theorems/ef349a89-a1d0-5720-b7a5-234869584015
-- title:
--   Bellman Certificate: eval1 pow
-- statement:
--   The Bellman Certificate construction uses the eval1 pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L225-L231
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L225-L231

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate

theorem FD1D.BellmanCertificate.eval1_pow (p : DPoly ℤ) (z : ℝ) (n : ℕ) :
    eval1 (p ^ n) z = eval1 p z ^ n := by sorry
