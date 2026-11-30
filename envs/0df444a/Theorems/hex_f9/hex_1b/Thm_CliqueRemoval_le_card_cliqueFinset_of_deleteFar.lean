-- Prove2me | Theorems.hex_f9.hex_1b.Thm_CliqueRemoval_le_card_cliqueFinset_of_deleteFar
-- name    : CliqueRemoval.le_card_cliqueFinset_of_deleteFar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:18:26.674277+00:00
-- url     : https://prove2.me/theorems/f91b3ce2-af2d-5d46-b3fe-1f1d5c23216d
-- title:
--   Clique Removal: le card clique Finset of delete Far
-- statement:
--   **Clique removal lemma, far form.** For every `r` and `ε > 0` there is `δ > 0` such that a
--   finite graph on `n` vertices that is `ε n²`-far from being `K_r`-free (in the sense of Mathlib's
--   `SimpleGraph.DeleteFar`) has at least `δ n^r` cliques of size `r`.
--
--   Source: https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/CliqueRemoval.lean#L149-L215
-- source:
--   https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/CliqueRemoval.lean#L149-L215

module
public import Mathlib
public import Definitions.hex_16.hex_50.Def_StabilityLib_CliqueCounting
public import Definitions.hex_cf.hex_86.Def_StabilityLib_CliqueRemoval
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open CliqueRemoval
variable {α : Type*} [DecidableEq α] [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]
  {P : Finpartition (univ : Finset α)}

theorem CliqueRemoval.le_card_cliqueFinset_of_deleteFar (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α)
      [DecidableRel G.Adj], G.DeleteFar (fun H ↦ H.CliqueFree r) (ε * (card α ^ 2 : ℕ)) →
        δ * card α ^ r ≤ #(G.cliqueFinset r) := by sorry
