-- Prove2me | Theorems.hex_f3.hex_08.Thm_Auto_aux_mToKPoint_erase_nonlast
-- name    : Auto.aux_mToKPoint_erase_nonlast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:44:20.736201+00:00
-- url     : https://prove2.me/theorems/f30815f2-548f-43d7-9f57-3e8236db792e
-- title:
--   Auto: aux m To KPoint erase nonlast
-- statement:
--   Auxiliary for Proposition `Auto.positivityM_memW0`, formalized as
--    `positivityM_nonnegative`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1223-L1280
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1223-L1280

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_mToKPoint_erase_nonlast (d : ℕ)
    (i : Fin (d + 2)) (hi : i ≠ Fin.last (d + 1))
    (z : RealVector (d + 2) × ℝ) (r : RealVector d) (q : ℝ) :
    (eraseVector i (mToKPoint (d + 2) (by omega) z
      ((aux_nonlastIndex (d + 1) i hi).insertNth q r)).1,
      eraseVector i (mToKPoint (d + 2) (by omega) z
        ((aux_nonlastIndex (d + 1) i hi).insertNth q r)).2) =
      mToKPoint (d + 1) (by omega) (eraseVector i z.1, z.2 - q) r := by sorry
