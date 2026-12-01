-- Prove2me | Theorems.hex_e4.hex_14.Thm_ThreeFlow_five_heavy_arith
-- name    : ThreeFlow.five_heavy_arith
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:42:43.017813+00:00
-- url     : https://prove2.me/theorems/e414045d-3a59-5fe8-9b23-aeb36d62b523
-- title:
--   Three Flow: five heavy arith
-- statement:
--   The Three Flow construction uses the five heavy arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L49-L56
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L49-L56

module
public import Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow

theorem ThreeFlow.five_heavy_arith {dS dR e : ℕ} {bS bR : ZMod 3} (h : dS + 2 * e = 5 + dR)
    (hb : bS = 1 + bR) (hS : DangV dS bS) (hR : Fine dR bR) : 3 ≤ e := by sorry
