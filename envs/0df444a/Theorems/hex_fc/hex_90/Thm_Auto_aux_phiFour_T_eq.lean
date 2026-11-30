-- Prove2me | Theorems.hex_fc.hex_90.Thm_Auto_aux_phiFour_T_eq
-- name    : Auto.aux_phiFour_T_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:37:08.746385+00:00
-- url     : https://prove2.me/theorems/fc90651a-8eea-406a-bb13-ebfb56d45b17
-- title:
--   Auto: aux phi Four T eq
-- statement:
--   The Auto construction uses the aux phi Four T eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4455-L4491
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4455-L4491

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

theorem Auto.aux_phiFour_T_eq (b : windowBasedBumpFunctions) (k : ℤ) :
    aux_sd_T (windowBasedBumpFunctions.phiFour b k) =
      fun x : ℝ => (2 : ℝ) ^ k *
        (aux_sd_T (windowBasedBumpFunctions.thetaTilde b) (x - (2 : ℝ) ^ (-k)) +
          (2 : ℝ) ^ (-k) *
            windowBasedBumpFunctions.theta b (x - (2 : ℝ) ^ (-k))) := by sorry
