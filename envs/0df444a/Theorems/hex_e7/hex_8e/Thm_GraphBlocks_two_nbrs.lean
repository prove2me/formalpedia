-- Prove2me | Theorems.hex_e7.hex_8e.Thm_GraphBlocks_two_nbrs
-- name    : GraphBlocks.two_nbrs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:50:26.887128+00:00
-- url     : https://prove2.me/theorems/e78e339d-d60e-51e0-a79b-413651490646
-- title:
--   Graph Blocks: two nbrs
-- statement:
--   The Graph Blocks construction uses the two nbrs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L342-L349
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L342-L349

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
variable {G}

theorem GraphBlocks.two_nbrs [Finite V] {S : Set V} (hS : IsNonseparable G S) (h3 : 3 ≤ S.ncard) {s : V}
    (hs : s ∈ S) : ∃ u ∈ S, ∃ u' ∈ S, u ≠ u' ∧ G.Adj s u ∧ G.Adj s u' := by sorry
