-- Prove2me | Theorems.hex_ea.hex_0c.Thm_Auto_aux_integralFctKernel_fourier_eq
-- name    : Auto.aux_integralFctKernel_fourier_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:58:06.952853+00:00
-- url     : https://prove2.me/theorems/ea0ce7d6-4fa8-5575-b4e0-0227e04f52bb
-- title:
--   Auto: aux integral Fct Kernel fourier eq
-- statement:
--   The Auto construction uses the aux integral Fct Kernel fourier eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1820-L1858
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1820-L1858

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
universe u

theorem Auto.aux_integralFctKernel_fourier_eq (psi : SchwartzMap ℝ ℝ) :
    FourierTransform.fourier
      (fun u : EuclideanSpace ℝ (Fin 2) =>
        (integralFctKernel (fun x => psi x) u : ℂ)) =
      aux_integralFctFourierKernel psi := by sorry
