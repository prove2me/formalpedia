-- Prove2me | Theorems.hex_ec.hex_76.Thm_Auto_aux_leftBump_psi_hypotheses
-- name    : Auto.aux_leftBump_psi_hypotheses
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:07:38.588022+00:00
-- url     : https://prove2.me/theorems/ec76e6ba-c2cc-5637-84c9-c74882276dfd
-- title:
--   Auto: aux left Bump psi hypotheses
-- statement:
--   The Auto construction uses the aux left Bump psi hypotheses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L4486-L4579
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L4486-L4579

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

theorem Auto.aux_leftBump_psi_hypotheses (b : windowBasedBumpFunctions) :
    aux_mainAuxiliaryTwoHypotheses (aux_leftBump_psi b) := by sorry
