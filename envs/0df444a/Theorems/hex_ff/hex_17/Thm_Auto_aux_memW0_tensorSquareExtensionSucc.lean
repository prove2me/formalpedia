-- Prove2me | Theorems.hex_ff.hex_17.Thm_Auto_aux_memW0_tensorSquareExtensionSucc
-- name    : Auto.aux_memW0_tensorSquareExtensionSucc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:29:29.351671+00:00
-- url     : https://prove2.me/theorems/ff17911f-92f9-527d-8429-ae67b118610c
-- title:
--   Auto: aux mem W0 tensor Square Extension Succ
-- statement:
--   Auxiliary for Proposition `Auto.positivityM_memW0`, formalized as
--    `positivityM_memW0`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L934-L960
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L934-L960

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

theorem Auto.aux_memW0_tensorSquareExtensionSucc (d : ℕ) (i : Fin (d + 1))
    (tildeM : MKernel d) (htildeM : MemW0 tildeM) (phi : ℝ → ℝ)
    (hphi : MemW0 phi) :
    MemW0 (fun y : RealVector (d + 1) × RealVector (d + 1) =>
      tildeM (eraseVector i y.1, eraseVector i y.2) * tensorSquare phi (y.1 i, y.2 i)) := by sorry
