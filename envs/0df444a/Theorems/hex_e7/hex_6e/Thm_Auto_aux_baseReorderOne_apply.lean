-- Prove2me | Theorems.hex_e7.hex_6e.Thm_Auto_aux_baseReorderOne_apply
-- name    : Auto.aux_baseReorderOne_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:29:56.500762+00:00
-- url     : https://prove2.me/theorems/e76edf66-1af4-5749-80de-67afdcec1e20
-- title:
--   Auto: aux base Reorder One apply
-- statement:
--   Auxiliary for Proposition `Auto.positivityM_memW0`, formalized as
--    `positivityM_nonnegative`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1915-L1918
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1915-L1918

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

theorem Auto.aux_baseReorderOne_apply (n : ℕ)
    (p : (RealVector 1 × RealVector 1) × RealVector (n - 1 + 1)) :
    aux_baseReorderOne n p = (p.2, (p.1.1 0, p.1.2 0)) := by sorry
