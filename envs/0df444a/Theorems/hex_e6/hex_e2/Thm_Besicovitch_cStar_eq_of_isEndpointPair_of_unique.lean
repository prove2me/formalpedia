-- Prove2me | Theorems.hex_e6.hex_e2.Thm_Besicovitch_cStar_eq_of_isEndpointPair_of_unique
-- name    : Besicovitch.cStar_eq_of_isEndpointPair_of_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:55:59.739204+00:00
-- url     : https://prove2.me/theorems/e6e2e77a-fb27-53be-8f93-dda9d6884b94
-- title:
--   Besicovitch: c Star eq of is Endpoint Pair of unique
-- statement:
--   A unique first coordinate of an endpoint pair is the infimum `cStar`.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/AlgebraicBasic.lean#L253-L261
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/AlgebraicBasic.lean#L253-L261

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.cStar_eq_of_isEndpointPair_of_unique {c B : ℝ} (h : IsEndpointPair c B)
    (h_unique : ∀ ⦃c' B' : ℝ⦄, IsEndpointPair c' B' → c' = c) : cStar = c := by sorry
