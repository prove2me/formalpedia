-- Prove2me | Theorems.hex_f2.hex_41.Thm_zmod_set_swap
-- name    : zmod_set_swap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T08:41:20.182329+00:00
-- url     : https://prove2.me/theorems/f2415872-c94f-412d-a5fa-e7ab81f6d8c6
-- title:
--   zmod set swap: zmod set swap
-- statement:
--   The set {0, b-a, b, 2b-a} is symmetric in the two repeated differences b and b-a:
--       swapping them (replacing a by -a, b by b-a) gives the same set.
--
--   Source: https://github.com/b-mehta/Polychromatic/blob/418967fa27405f92343e1e1c98c268793d90f914/Polychromatic/FourThree/Combi/BlockColour.lean#L61-L62
-- source:
--   https://github.com/b-mehta/Polychromatic/blob/418967fa27405f92343e1e1c98c268793d90f914/Polychromatic/FourThree/Combi/BlockColour.lean#L61-L62

import Definitions.hex_6b.hex_30.Def_Polychromatic_Colouring
import Definitions.hex_25.hex_32.Def_Polychromatic_PolychromNumber
import Definitions.hex_a4.hex_81.Def_Polychromatic_ForMathlib_Misc
import Mathlib.Algebra.Ring.AddAut
import Definitions.hex_0e.hex_30.Def_Polychromatic_FourThree_Combi_BlockColour
set_option autoImplicit true
open Finset Pointwise

theorem zmod_set_swap (m : ℕ) (a b : ℤ) : zmod_set m (-a) (b - a) = zmod_set m a b := by sorry
