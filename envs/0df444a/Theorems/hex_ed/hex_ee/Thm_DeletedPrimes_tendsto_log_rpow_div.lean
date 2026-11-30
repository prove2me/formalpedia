-- Prove2me | Theorems.hex_ed.hex_ee.Thm_DeletedPrimes_tendsto_log_rpow_div
-- name    : DeletedPrimes.tendsto_log_rpow_div
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-23T21:49:35.944544+00:00
-- url     : https://prove2.me/theorems/edeeb917-8f64-496d-8112-2b8bf523ab80
-- title:
--   Deleted Primes: tendsto log rpow div
-- statement:
--   The Deleted Primes construction uses the tendsto log rpow div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/BingoBaggins/deleted-primes/blob/8018e151c53b7ca4ffb0035ca3f455f1254bcdc8/DeletedPrimes/GoodScales.lean#L143-L147
-- source:
--   https://github.com/BingoBaggins/deleted-primes/blob/8018e151c53b7ca4ffb0035ca3f455f1254bcdc8/DeletedPrimes/GoodScales.lean#L143-L147

import Definitions.hex_01.hex_f7.Def_DeletedPrimes_Basic
import Definitions.hex_7a.hex_a0.Def_DeletedPrimes_GoodScales
set_option autoImplicit false
open Real Filter Topology
open DeletedPrimes
noncomputable section
open Classical

theorem DeletedPrimes.tendsto_log_rpow_div (b : ℝ) :
    Tendsto (fun x : ℝ => Real.log (x ^ b) / Real.log x) atTop (𝓝 b) := by sorry
