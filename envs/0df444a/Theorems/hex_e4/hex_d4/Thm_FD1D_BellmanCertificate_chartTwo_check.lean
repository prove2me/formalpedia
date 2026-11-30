-- Prove2me | Theorems.hex_e4.hex_d4.Thm_FD1D_BellmanCertificate_chartTwo_check
-- name    : FD1D.BellmanCertificate.chartTwo_check
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:30.831548+00:00
-- url     : https://prove2.me/theorems/e4d4babb-f71b-58bf-868d-f422c0189790
-- title:
--   Bellman Certificate: chart Two check
-- statement:
--   The Bellman Certificate construction uses the chart Two check property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L581-L582
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L581-L582

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem FD1D.BellmanCertificate.chartTwo_check : allNonnegative3 chartTwo = true := by sorry
