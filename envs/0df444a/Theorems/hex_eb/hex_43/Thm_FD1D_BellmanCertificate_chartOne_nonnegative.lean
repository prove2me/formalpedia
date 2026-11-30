-- Prove2me | Theorems.hex_eb.hex_43.Thm_FD1D_BellmanCertificate_chartOne_nonnegative
-- name    : FD1D.BellmanCertificate.chartOne_nonnegative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:49.546832+00:00
-- url     : https://prove2.me/theorems/eb434bf6-c424-5825-a56d-ef3c50c8b1a2
-- title:
--   Bellman Certificate: chart One nonnegative
-- statement:
--   The Bellman Certificate construction uses the chart One nonnegative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L606-L614
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L606-L614

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate

theorem FD1D.BellmanCertificate.chartOne_nonnegative
    {u v z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z) :
    0 ≤ bellmanRealAt (2 * u + 2 * v + z) (-u) (u + v) := by sorry
