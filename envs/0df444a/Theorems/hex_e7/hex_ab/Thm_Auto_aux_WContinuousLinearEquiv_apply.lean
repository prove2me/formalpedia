-- Prove2me | Theorems.hex_e7.hex_ab.Thm_Auto_aux_WContinuousLinearEquiv_apply
-- name    : Auto.aux_WContinuousLinearEquiv_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:07:30.026964+00:00
-- url     : https://prove2.me/theorems/e7abc2c9-9af8-570a-b4fe-19ab9f428083
-- title:
--   Auto: aux WContinuous Linear Equiv apply
-- statement:
--   This auxiliary identity identifies the raw matrix notation `W` with its
--   continuous-linear-equivalence implementation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L175-L178
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L175-L178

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

theorem Auto.aux_WContinuousLinearEquiv_apply (u : Fin 2) (v : RealPlane) :
    aux_WContinuousLinearEquiv u v = W u v := by sorry
