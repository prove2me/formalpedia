-- Prove2me | Theorems.hex_fa.hex_18.Thm_Auto_aux_mainTwisted_memLp_of_const_oneRescaled
-- name    : Auto.aux_mainTwisted_memLp_of_const_oneRescaled
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:15:13.174125+00:00
-- url     : https://prove2.me/theorems/fa188d1e-8f5f-562a-8183-54c4028ef4b3
-- title:
--   Auto: aux main Twisted mem Lp of const one Rescaled
-- statement:
--   The Auto construction uses the aux main Twisted mem Lp of const one Rescaled property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L11536-L11549
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L11536-L11549

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
open Filter Finset Topology

theorem Auto.aux_mainTwisted_memLp_of_const_oneRescaled
    {psi chi : ℝ → ℝ} {a lambda : ℝ}
    (hpsi : MemLp psi 2 volume) (ha : a ≠ 0) (hlambda : 0 < lambda)
    (heq : psi = fun x ↦ a * aux_oneRescaled lambda chi x) :
    MemLp chi 2 volume := by sorry
