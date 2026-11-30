-- Prove2me | Theorems.hex_f7.hex_b5.Thm_Dipath_covered_partwise_covered_partwise_refine
-- name    : Dipath.covered_partwise.covered_partwise_refine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:33:36.268302+00:00
-- url     : https://prove2.me/theorems/f7b5084c-9710-5516-b693-28f13b45c615
-- title:
--   covered partwise: covered partwise refine
-- statement:
--   If a dipath γ can be covered in n+1 parts, it can also be covered in (k+1) * (n+1) parts
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/path_cover.lean#L340-L352
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/path_cover.lean#L340-L352

import Definitions.hex_ca.hex_19.Def_Lean4_cover_lemma
import Definitions.hex_17.hex_a7.Def_Lean4_dipath_subtype
import Definitions.hex_f9.hex_dd.Def_Lean4_SplitPath_split_properties
import Definitions.hex_20.hex_65.Def_Lean4_path_cover
set_option autoImplicit true
open Set
open scoped unitInterval
noncomputable section
open Dipath
variable {X : dTopCat} {X₀ X₁ : Set X}
open covered
open Dipath.covered_partwise

theorem Dipath.covered_partwise.covered_partwise_refine (hX : X₀ ∪ X₁ = Set.univ) (n k : ℕ) :
    Π {x₀ x₁ : X} {γ : Dipath x₀ x₁}, covered_partwise hX γ n → covered_partwise hX  γ ((n + 1) * (k + 1) - 1) := by sorry
