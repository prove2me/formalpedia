-- Prove2me | Theorems.hex_de.hex_00.Thm_Auto_aux_smoothing_realRescaled_integrable
-- name    : Auto.aux_smoothing_realRescaled_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:41.307294+00:00
-- url     : https://prove2.me/theorems/de00ff33-ec41-46ff-893f-7222fc39ae5d
-- title:
--   Auto: aux smoothing real Rescaled integrable
-- statement:
--   The Auto construction uses the aux smoothing real Rescaled integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1596-L1600
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1596-L1600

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

theorem Auto.aux_smoothing_realRescaled_integrable (psi : ℝ → ℝ) (t : ℝ)
    (hpsi : Integrable psi) (ht : 0 < t) :
    Integrable (aux_realRescaled t psi) := by sorry
