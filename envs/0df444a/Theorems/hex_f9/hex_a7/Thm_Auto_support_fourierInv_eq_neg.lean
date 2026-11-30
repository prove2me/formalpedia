-- Prove2me | Theorems.hex_f9.hex_a7.Thm_Auto_support_fourierInv_eq_neg
-- name    : Auto.support_fourierInv_eq_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:32:53.691155+00:00
-- url     : https://prove2.me/theorems/f9a76120-65a5-4885-ac1a-95d8d7825603
-- title:
--   Auto: support fourier Inv eq neg
-- statement:
--   The inverse transform is the transform reflected, so the supports are negatives.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L462-L468
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L462-L468

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory ContinuousLinearMap
open scoped Pointwise Convolution
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem Auto.support_fourierInv_eq_neg (a : 𝓢(V, ℂ)) :
    Function.support (fun x : V ↦ (𝓕⁻ a) x)
      = -Function.support (fun x : V ↦ (𝓕 a) x) := by sorry
