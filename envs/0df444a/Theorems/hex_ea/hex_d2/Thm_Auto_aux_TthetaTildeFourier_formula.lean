-- Prove2me | Theorems.hex_ea.hex_d2.Thm_Auto_aux_TthetaTildeFourier_formula
-- name    : Auto.aux_TthetaTildeFourier_formula
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:06:37.527053+00:00
-- url     : https://prove2.me/theorems/ead2d4a1-0e9f-46a4-8866-e81146cfee0c
-- title:
--   Auto: aux Ttheta Tilde Fourier formula
-- statement:
--   The Auto construction uses the aux Ttheta Tilde Fourier formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L5198-L5223
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L5198-L5223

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

theorem Auto.aux_TthetaTildeFourier_formula (b : windowBasedBumpFunctions)
    (m : ℕ) (xi : ℝ) :
    iteratedDeriv m (aux_TthetaTildeFourier b) xi =
      -((m : ℂ) * iteratedDeriv m (aux_thetaTildeFourier b) xi +
        (xi : ℂ) * iteratedDeriv (m + 1) (aux_thetaTildeFourier b) xi) := by sorry
