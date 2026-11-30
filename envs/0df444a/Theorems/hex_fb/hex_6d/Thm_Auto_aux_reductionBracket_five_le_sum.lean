-- Prove2me | Theorems.hex_fb.hex_6d.Thm_Auto_aux_reductionBracket_five_le_sum
-- name    : Auto.aux_reductionBracket_five_le_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:48:23.587683+00:00
-- url     : https://prove2.me/theorems/fb6df139-b859-5787-af93-1f6c0c0de00e
-- title:
--   Auto: aux reduction Bracket five le sum
-- statement:
--   Keeping the three padding slots in a finite eight-slot table can only
--   increase the sum of its first five entries.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3159-L3163
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3159-L3163

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_reductionBracket_five_le_sum (f : Fin 8 → ℝ)
    (h5 : 0 ≤ f 5) (h6 : 0 ≤ f 6) (h7 : 0 ≤ f 7) :
    f 0 + f 1 + f 2 + f 3 + f 4 ≤ ∑ slot : Fin 8, f slot := by sorry
