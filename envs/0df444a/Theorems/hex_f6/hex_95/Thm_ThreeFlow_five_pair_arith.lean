-- Prove2me | Theorems.hex_f6.hex_95.Thm_ThreeFlow_five_pair_arith
-- name    : ThreeFlow.five_pair_arith
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:42:44.973641+00:00
-- url     : https://prove2.me/theorems/f6952c91-90df-57ef-a639-2da2e2b7528b
-- title:
--   Three Flow: five pair arith
-- statement:
--   The Three Flow construction uses the five pair arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L58-L68
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L58-L68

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

theorem ThreeFlow.five_pair_arith {dB dB' dZ dY e : ℕ} {bB bB' bZ bY : ZMod 3}
    (h : dB + dB' = dZ + dY + 2 * e) (hb : bB + bB' = bZ + bY) (hB : DangV dB bB)
    (hB' : DangV dB' bB') (hZ : Fine dZ bZ) (hYF : Fine dY bY) (hY7 : ¬ (dY = 7 ∧ bY = -1))
    (hY : ∃ D' t : ℕ, D' + 2 * t = 5 + dY ∧ 3 ≤ t ∧ Roomy D' (bY + 1)) :
    (dZ = 6 ∧ bZ = 0 ∧ dB = 7 ∧ dB' = 7) ∨ dZ = 5 := by sorry
