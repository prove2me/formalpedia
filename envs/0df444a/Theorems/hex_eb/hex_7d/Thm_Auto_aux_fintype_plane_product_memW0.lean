-- Prove2me | Theorems.hex_eb.hex_7d.Thm_Auto_aux_fintype_plane_product_memW0
-- name    : Auto.aux_fintype_plane_product_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:49:12.289727+00:00
-- url     : https://prove2.me/theorems/eb7d7c00-862a-5117-8fee-419a370f907e
-- title:
--   Auto: aux fintype plane product mem W0
-- statement:
--   A finite tensor product of two-dimensional Wiener functions is Wiener.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L930-L993
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L930-L993

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_fintype_plane_product_memW0 (d : ℕ)
    (f : Fin d → RealPlane → ℝ) (hf : ∀ a, MemW0 (f a)) :
    MemW0 (fun y : RealVector d × RealVector d =>
      ∏ a, f a (y.1 a, y.2 a)) := by sorry
