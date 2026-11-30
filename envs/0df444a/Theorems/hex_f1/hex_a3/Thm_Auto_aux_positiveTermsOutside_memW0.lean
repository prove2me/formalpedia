-- Prove2me | Theorems.hex_f1.hex_a3.Thm_Auto_aux_positiveTermsOutside_memW0
-- name    : Auto.aux_positiveTermsOutside_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:10:06.541361+00:00
-- url     : https://prove2.me/theorems/f1a3e0a8-1e66-52b4-b837-bbeca8698253
-- title:
--   Auto: aux positive Terms Outside mem W0
-- statement:
--   The Auto construction uses the aux positive Terms Outside mem W0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L1043-L1058
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L1043-L1058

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

theorem Auto.aux_positiveTermsOutside_memW0 {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (j : ℤ) : MemW0 (aux_positiveTermsOutside γ i j) := by sorry
