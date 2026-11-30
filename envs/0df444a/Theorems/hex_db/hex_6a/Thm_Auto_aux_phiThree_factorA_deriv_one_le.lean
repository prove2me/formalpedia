-- Prove2me | Theorems.hex_db.hex_6a.Thm_Auto_aux_phiThree_factorA_deriv_one_le
-- name    : Auto.aux_phiThree.factorA_deriv_one_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:31.832079+00:00
-- url     : https://prove2.me/theorems/db6ae6ca-3a09-447a-8959-0ff4e22e8701
-- title:
--   aux phi Three: factor A deriv one le
-- statement:
--   The aux phi Three construction uses the factor A deriv one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2291-L2299
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2291-L2299

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
open Auto.aux_phiThree

theorem Auto.aux_phiThree.factorA_deriv_one_le (k : ℤ) (x : ℝ) :
    ‖iteratedDeriv 1 (factorA k) x‖ ≤ 4 := by sorry
