-- Prove2me | Theorems.hex_7d.hex_7f.Thm_Kourovka_ProductPaths_axis_axis_ne
-- name    : Kourovka.ProductPaths.axis_axis_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T03:34:13.047891+00:00
-- url     : https://prove2.me/theorems/7d7fa25c-8900-4d1c-b9e6-21260b0fe895
-- title:
--   Product Paths: axis axis ne
-- statement:
--   The Product Paths construction uses the axis axis ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Achxy/k-5-38/blob/4330f0513173258259f0585d1c1b8a624fda59d2/Kourovka/PathExpansion.lean#L82-L83
-- source:
--   https://github.com/Achxy/k-5-38/blob/4330f0513173258259f0585d1c1b8a624fda59d2/Kourovka/PathExpansion.lean#L82-L83

import Definitions.hex_f9.hex_af.Def_Kourovka_PathExtension
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Definitions.hex_5f.hex_b1.Def_Kourovka_PathExpansion
set_option autoImplicit true
open Kourovka
open Kourovka.ProductPaths
variable {A B : Type*} [Group A] [Group B]

theorem Kourovka.ProductPaths.axis_axis_ne (i j : Bool) (hij : i ≠ j) (x : A × B) : axis i (axis j x) = 1 := by sorry
