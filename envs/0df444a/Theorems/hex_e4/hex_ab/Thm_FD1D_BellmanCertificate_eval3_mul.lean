-- Prove2me | Theorems.hex_e4.hex_ab.Thm_FD1D_BellmanCertificate_eval3_mul
-- name    : FD1D.BellmanCertificate.eval3_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:08:01.344605+00:00
-- url     : https://prove2.me/theorems/e4abbab4-7a07-4a5e-8462-ab3092cdb541
-- title:
--   Bellman Certificate: eval3 mul
-- statement:
--   The Bellman Certificate construction uses the eval3 mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L288-L295
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L288-L295

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate

theorem FD1D.BellmanCertificate.eval3_mul (p q : Poly3) (u v z : ℝ) :
    eval3 (p * q) u v z = eval3 p u v z * eval3 q u v z := by sorry
