-- Prove2me | Theorems.hex_df.hex_74.Thm_Auto_disjoint_coneSector_outer_inner
-- name    : Auto.disjoint_coneSector_outer_inner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:36:05.83653+00:00
-- url     : https://prove2.me/theorems/df74cba6-f50c-5fb7-8016-d3687bdb18fa
-- title:
--   Auto: disjoint cone Sector outer inner
-- statement:
--   **The second forbidden sum**: `Γ₁ + Γ₄` and `Γ₂ + Γ₃` are disjoint.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L575-L598
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L575-L598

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
open scoped Pointwise SchwartzMap
variable {a h : ℝ} {I₁ I₂ I₃ I₄ : Set ℝ}

theorem Auto.disjoint_coneSector_outer_inner (ha : 0 < a) (hh : 0 < h)
    (h12 : ∀ s ∈ I₁, ∀ t ∈ I₂, 2 * h ≤ t - s)
    (h23 : ∀ s ∈ I₂, ∀ t ∈ I₃, 2 * h ≤ t - s)
    (h34 : ∀ s ∈ I₃, ∀ t ∈ I₄, 2 * h ≤ t - s) :
    Disjoint (coneSector a h I₁ + coneSector a h I₄)
      (coneSector a h I₂ + coneSector a h I₃) := by sorry
