-- Prove2me | Theorems.hex_dd.hex_5d.Thm_FD1D_BellmanCertificate_chartThree_nonnegative
-- name    : FD1D.BellmanCertificate.chartThree_nonnegative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:58:28.90323+00:00
-- url     : https://prove2.me/theorems/dd5d1294-f566-4109-9907-3ebf32402800
-- title:
--   Bellman Certificate: chart Three nonnegative
-- statement:
--   The Bellman Certificate construction uses the chart Three nonnegative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L626-L634
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L626-L634

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate

theorem FD1D.BellmanCertificate.chartThree_nonnegative
    {u v z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z) :
    0 ≤ bellmanRealAt (u + 2 * v + z) (-u - 2 * v) v := by sorry
