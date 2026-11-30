-- Prove2me | Theorems.hex_ec.hex_1a.Thm_RemovalLemma_le_labelledCopyCount_of_deleteFar
-- name    : RemovalLemma.le_labelledCopyCount_of_deleteFar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T05:03:29.554696+00:00
-- url     : https://prove2.me/theorems/ec1ad98a-9888-5439-bd36-6180b8e14652
-- title:
--   Removal Lemma: le labelled Copy Count of delete Far
-- statement:
--   **Graph removal lemma, far form** (Erdős–Frankl–Rödl 1986). For every finite graph `H` and
--   every `ε > 0` there is `δ > 0` such that every finite graph on `n` vertices that is `ε n²`-far from
--   being `H`-free has at least `δ n ^ (card β)` labelled copies of `H`.
--
--   Source: https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/Solution.lean#L48-L53
-- source:
--   https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/Solution.lean#L48-L53

module
public import Mathlib
public import Definitions.hex_36.hex_a7.Def_RemovalLib_GraphRemoval
public import Definitions.hex_e1.hex_c0.Def_GraphRemovalLemma_Solution
public import Theorems.hex_4e.hex_ea.Thm_GraphRemoval_le_labelledCopyCount_of_deleteFar

set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open RemovalLemma

theorem RemovalLemma.le_labelledCopyCount_of_deleteFar {β : Type} [Fintype β] (H : SimpleGraph β) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α)
      [DecidableRel G.Adj], G.DeleteFar (fun G' ↦ H.Free G') (ε * (card α ^ 2 : ℕ)) →
        δ * card α ^ card β ≤ G.labelledCopyCount H := by sorry
