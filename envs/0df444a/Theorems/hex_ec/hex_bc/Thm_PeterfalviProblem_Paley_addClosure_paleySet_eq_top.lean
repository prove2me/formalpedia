-- Prove2me | Theorems.hex_ec.hex_bc.Thm_PeterfalviProblem_Paley_addClosure_paleySet_eq_top
-- name    : PeterfalviProblem.Paley.addClosure_paleySet_eq_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:33:01.209642+00:00
-- url     : https://prove2.me/theorems/ecbcce5f-e412-4eda-a625-db83fc59bf0c
-- title:
--   Paley: add Closure paley Set eq top
-- statement:
--   In a finite field of characteristic three with `|F| ≡ 3 (mod 4)` and `|F| > 9`, the Paley set
--   generates the additive group. For example, `F = 𝔽_{3^q}` with `q ≥ 3` odd.
--
--   The proof counts. `T` is disjoint from `-T`, because `-1` is not a square. So the subgroup that
--   `T` generates has at least `2 |T| ≥ (|F| - 3)/2` elements. A proper subgroup has at most
--   `|F| / 3` elements.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Algebra/PaleySet.lean#L210-L270
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Algebra/PaleySet.lean#L210-L270

import Mathlib.FieldTheory.Finite.Basic
import Definitions.hex_18.hex_e5.Def_PeterfalviProblem_Algebra_PaleySet
set_option autoImplicit false
open PeterfalviProblem PeterfalviProblem.Paley
open Finset
variable {F : Type*} [Field F]

theorem PeterfalviProblem.Paley.addClosure_paleySet_eq_top [Fintype F] (h3 : ringChar F = 3)
    (h4 : Fintype.card F % 4 = 3) (h9 : 9 < Fintype.card F) :
    AddSubgroup.closure (paleySet F) = ⊤ := by sorry
