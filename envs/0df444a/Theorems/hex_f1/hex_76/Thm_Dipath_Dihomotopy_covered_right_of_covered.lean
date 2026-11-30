-- Prove2me | Theorems.hex_f1.hex_76.Thm_Dipath_Dihomotopy_covered_right_of_covered
-- name    : Dipath.Dihomotopy.covered_right_of_covered
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:34:37.102137+00:00
-- url     : https://prove2.me/theorems/f1762248-9ce5-509b-8084-288e138a29b2
-- title:
--   Dihomotopy: covered right of covered
-- statement:
--   If `F : γ₁ ∼ γ₂` is a dihomotopy of directed paths, and `F` is covered, then `γ₂` is covered.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_cover.lean#L403-L407
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_cover.lean#L403-L407

import Definitions.hex_20.hex_65.Def_Lean4_path_cover
import Definitions.hex_d8.hex_2e.Def_Lean4_split_dihomotopy
import Definitions.hex_2e.hex_0f.Def_Lean4_dihomotopy_cover
set_option autoImplicit true
open Set DirectedMap
open scoped unitInterval
noncomputable section
open Dipath
open Dipath.Dihomotopy
variable {X : dTopCat} {X₀ X₁ : Set X} {x y : X} {γ₁ γ₂ : Dipath x y}

theorem Dipath.Dihomotopy.covered_right_of_covered {F : Dihomotopy γ₁ γ₂} {hX : X₀ ∪ X₁ = univ} (hF : covered hX F) :
    Dipath.covered hX γ₂ := by sorry
