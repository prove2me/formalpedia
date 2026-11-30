-- Prove2me | Theorems.hex_f3.hex_29.Thm_FD1D_BellmanCertificate_eval2_add
-- name    : FD1D.BellmanCertificate.eval2_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:56:44.998248+00:00
-- url     : https://prove2.me/theorems/f329fe62-d64d-422a-898a-ed08f8050dba
-- title:
--   Bellman Certificate: eval2 add
-- statement:
--   The Bellman Certificate construction uses the eval2 add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L238-L243
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L238-L243

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate

theorem FD1D.BellmanCertificate.eval2_add (p q : DPoly (DPoly ℤ)) (v z : ℝ) :
    eval2 (p + q) v z = eval2 p v z + eval2 q v z := by sorry
