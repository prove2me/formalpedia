-- Prove2me | Theorems.hex_e0.hex_f2.Thm_Auto_aux_mainBumpTwo_variationBound_of_oneRescaled
-- name    : Auto.aux_mainBumpTwo_variationBound_of_oneRescaled
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:36:25.074976+00:00
-- url     : https://prove2.me/theorems/e0f25821-5588-5ad7-b2bd-d8bd6811e17c
-- title:
--   Auto: aux main Bump Two variation Bound of one Rescaled
-- statement:
--   The Auto construction uses the aux main Bump Two variation Bound of one Rescaled property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L4283-L4309
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L4283-L4309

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

theorem Auto.aux_mainBumpTwo_variationBound_of_oneRescaled {n : ℕ} (lambda : ℝ)
    (hlambda : 0 < lambda) (A : ℝ) (phi : ℝ → ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (hA : aux_variationBound A (aux_oneRescaled lambda phi) f) :
    aux_variationBound A phi f := by sorry
