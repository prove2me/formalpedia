-- Prove2me | Theorems.hex_db.hex_cb.Thm_Auto_schwartzMul_apply
-- name    : Auto.schwartzMul_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:29:56.538981+00:00
-- url     : https://prove2.me/theorems/dbcbbf3d-1f29-40e5-be6a-3e1b7f1ce3e6
-- title:
--   Auto: schwartz Mul apply
-- statement:
--   The Auto construction uses the schwartz Mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L432-L433
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L432-L433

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
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem Auto.schwartzMul_apply (a b : 𝓢(V, ℂ)) (x : V) :
    schwartzMul a b x = a x * b x := by sorry
