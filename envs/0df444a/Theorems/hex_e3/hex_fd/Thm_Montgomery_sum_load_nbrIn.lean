-- Prove2me | Theorems.hex_e3.hex_fd.Thm_Montgomery_sum_load_nbrIn
-- name    : Montgomery.sum_load_nbrIn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:17:54.332631+00:00
-- url     : https://prove2.me/theorems/e3fd5c08-f28b-4905-81f2-22ce18f50a59
-- title:
--   Montgomery: sum load nbr In
-- statement:
--   The loads at `v` towards part `i` sum to the weight on the cliques through `v`.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L398-L407
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L398-L407

module
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.sum_load_nbrIn (hG : IsPartite G part) (ψ : Finset V → ℝ) {v : V} {i : Fin r}
    (hi : i ≠ part v) : ∑ u ∈ nbrIn G part v i, load r G ψ v u = vload r G ψ v := by sorry
