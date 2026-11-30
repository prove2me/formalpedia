-- Prove2me | Theorems.hex_dd.hex_06.Thm_Auto_aux_phiThree_norm_iteratedDeriv_factorA_le
-- name    : Auto.aux_phiThree.norm_iteratedDeriv_factorA_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:35:13.25529+00:00
-- url     : https://prove2.me/theorems/dd06314b-57e0-5e60-aed3-e8c8de16847f
-- title:
--   aux phi Three: norm iterated Deriv factor A le
-- statement:
--   The aux phi Three construction uses the norm iterated Deriv factor A le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2235-L2254
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2235-L2254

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

theorem Auto.aux_phiThree.norm_iteratedDeriv_factorA_le (k : ℤ) (q : ℕ) (hq : q ≠ 0) (x : ℝ) :
    ‖iteratedDeriv q (factorA k) x‖ ≤
      (2 : ℝ) ^ k * ((2 : ℝ) ^ (-k)) ^ q *
        ((2 * Real.pi) ^ q / (q + 1 : ℝ)) := by sorry
