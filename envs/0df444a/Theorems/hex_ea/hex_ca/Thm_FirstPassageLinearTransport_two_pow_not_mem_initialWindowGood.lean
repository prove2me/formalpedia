-- Prove2me | Theorems.hex_ea.hex_ca.Thm_FirstPassageLinearTransport_two_pow_not_mem_initialWindowGood
-- name    : FirstPassageLinearTransport.two_pow_not_mem_initialWindowGood
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T11:11:27.832993+00:00
-- url     : https://prove2.me/theorems/eacaa79f-7bfb-410d-82d3-37e704ed9541
-- title:
--   First Passage Linear Transport: two pow not mem initial Window Good
-- statement:
--   A positive power of two violates the lower central envelope at its own
--   halving time.
--
--   Source: https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/ShrinkingBarrierCore.lean#L94-L106
-- source:
--   https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/ShrinkingBarrierCore.lean#L94-L106

import Definitions.hex_f8.hex_ed.Def_FirstPassageLinearTransport_Parameters
import Definitions.hex_55.hex_b4.Def_FirstPassageLinearTransport_TimeSupportTransport
import Definitions.hex_5c.hex_87.Def_FirstPassageLinearTransport_ShrinkingBarrierCore
set_option autoImplicit true
open FirstPassageLinearTransport
open scoped Real
noncomputable section

theorem FirstPassageLinearTransport.two_pow_not_mem_initialWindowGood
    {q : ℕ} (hq : 1 ≤ q) {t : ℝ} (htA : t < a0) :
    2 ^ q ∉ initialWindowGood t := by sorry
