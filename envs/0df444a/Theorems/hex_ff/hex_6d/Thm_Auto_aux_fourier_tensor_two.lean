-- Prove2me | Theorems.hex_ff.hex_6d.Thm_Auto_aux_fourier_tensor_two
-- name    : Auto.aux_fourier_tensor_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:14:33.644238+00:00
-- url     : https://prove2.me/theorems/ff6d7edb-eef6-5942-8425-4f2ab018935a
-- title:
--   Auto: aux fourier tensor two
-- statement:
--   The product Fourier factorization used in the support calculation of
--   `integralFct` (Lemma `Auto.integralFct`).
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1128-L1176
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1128-L1176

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

theorem Auto.aux_fourier_tensor_two (f g : ℝ → ℝ) (xi : EuclideanSpace ℝ (Fin 2)) :
    FourierTransform.fourier (fun u : EuclideanSpace ℝ (Fin 2) =>
      (f (u 0) * g (u 1) : ℂ)) xi =
    FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (xi 0) *
      FourierTransform.fourier (fun x : ℝ => (g x : ℂ)) (xi 1) := by sorry
