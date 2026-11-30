-- Prove2me | Theorems.hex_fb.hex_74.Thm_Auto_sum_split_padSchwartz
-- name    : Auto.sum_split_padSchwartz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:56:59.279138+00:00
-- url     : https://prove2.me/theorems/fb7416a0-38bb-4485-a1f0-f86c7fc9f3d5
-- title:
--   Auto: sum split pad Schwartz
-- statement:
--   The eleven-class decomposition of a sum over the whole family.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L2017-L2026
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L2017-L2026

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
open SchwartzMap FourierTransform MeasureTheory
open scoped Pointwise SchwartzMap ComplexConjugate

theorem Auto.sum_split_padSchwartz {N : ℕ} (f : Fin N → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    {β : Type*} [AddCommMonoid β] (T : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) → β) :
    (∑ j : Fin N, T (f j))
      = ∑ r ∈ Finset.range 11, ∑ m ∈ Finset.range (classSize N r),
          T (padSchwartz f (r + 11 * m)) := by sorry
