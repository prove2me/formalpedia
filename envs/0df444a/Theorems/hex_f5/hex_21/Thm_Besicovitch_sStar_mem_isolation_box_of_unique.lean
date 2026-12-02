-- Prove2me | Theorems.hex_f5.hex_21.Thm_Besicovitch_sStar_mem_isolation_box_of_unique
-- name    : Besicovitch.sStar_mem_isolation_box_of_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:58:24.521527+00:00
-- url     : https://prove2.me/theorems/f521b6fa-4658-58ef-bd1d-8c34c4b1575d
-- title:
--   Besicovitch: s Star mem isolation box of unique
-- statement:
--   Uniqueness upgrades the lower endpoint bound from weak to strict.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/AlgebraicBasic.lean#L269-L280
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/AlgebraicBasic.lean#L269-L280

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.sStar_mem_isolation_box_of_unique {c B : ℝ} (h : IsEndpointPair c B)
    (h_unique : ∀ ⦃c' B' : ℝ⦄, IsEndpointPair c' B' → c' = c) :
    6933064218259048 / 10 ^ 16 < sStar ∧
      sStar < 6933064218259050 / 10 ^ 16 := by sorry
