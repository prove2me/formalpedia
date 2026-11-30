-- Prove2me | Theorems.hex_fa.hex_6e.Thm_Auto_aux_tensorSquareExtension_memW0
-- name    : Auto.aux_tensorSquareExtension_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:40:22.268138+00:00
-- url     : https://prove2.me/theorems/fa6ee1b0-26d8-56af-99ea-daf305263007
-- title:
--   Auto: aux tensor Square Extension mem W0
-- statement:
--   Auxiliary for Proposition `Auto.positivityM_memW0`, formalized as
--    `positivityM_memW0`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1071-L1087
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1071-L1087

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

theorem Auto.aux_tensorSquareExtension_memW0 (n k : ℕ) (hk : 1 ≤ k) (_hkn : k ≤ n)
    (i : Fin k) (tildeM : MKernel (k - 1)) (htildeM : MemW0 tildeM)
    (_htildeM_nonneg : ∀ y, 0 ≤ tildeM y) (phi : ℝ → ℝ) (hphi : MemW0 phi) :
    MemW0 (tensorSquareExtension k hk i tildeM phi) := by sorry
