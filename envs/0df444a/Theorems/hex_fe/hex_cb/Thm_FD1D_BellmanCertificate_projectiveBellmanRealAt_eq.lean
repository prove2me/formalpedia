-- Prove2me | Theorems.hex_fe.hex_cb.Thm_FD1D_BellmanCertificate_projectiveBellmanRealAt_eq
-- name    : FD1D.BellmanCertificate.projectiveBellmanRealAt_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:09.081682+00:00
-- url     : https://prove2.me/theorems/fecbd3b0-9167-500d-8b33-f1f11e74fb02
-- title:
--   Bellman Certificate: projective Bellman Real At eq
-- statement:
--   The Bellman Certificate construction uses the projective Bellman Real At eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L482-L487
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L482-L487

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate

theorem FD1D.BellmanCertificate.projectiveBellmanRealAt_eq
    {den s num v : ℝ} (hden : den ≠ 0) :
    projectiveBellmanRealAt den s num v =
      den ^ 5 * bellmanRealAt s (num / den) v := by sorry
