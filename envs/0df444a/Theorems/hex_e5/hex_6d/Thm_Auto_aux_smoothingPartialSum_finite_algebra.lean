-- Prove2me | Theorems.hex_e5.hex_6d.Thm_Auto_aux_smoothingPartialSum_finite_algebra
-- name    : Auto.aux_smoothingPartialSum_finite_algebra
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:02:04.3258+00:00
-- url     : https://prove2.me/theorems/e56d2fbc-acd1-5f21-95a9-fcb9b0be0869
-- title:
--   Auto: aux smoothing Partial Sum finite algebra
-- statement:
--   The Auto construction uses the aux smoothing Partial Sum finite algebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1529-L1553
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1529-L1553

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

theorem Auto.aux_smoothingPartialSum_finite_algebra
    (b : windowBasedBumpFunctions) (N : ℕ) (hN : 1 ≤ N) :
    windowBasedBumpFunctions.smoothingPartialSum b N =
      fun x ↦ aux_realConvolution (aux_indicator (Set.Ico 0 1))
        (aux_smoothing_R b (-(N : ℤ))) x -
        aux_realConvolution (aux_smoothing_G b) (aux_smoothing_R b ((N : ℤ) + 1)) x := by sorry
