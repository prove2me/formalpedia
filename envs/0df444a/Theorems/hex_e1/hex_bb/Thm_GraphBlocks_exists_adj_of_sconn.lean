-- Prove2me | Theorems.hex_e1.hex_bb.Thm_GraphBlocks_exists_adj_of_sconn
-- name    : GraphBlocks.exists_adj_of_sconn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:29:51.843824+00:00
-- url     : https://prove2.me/theorems/e1bb0ed6-7757-535e-b58c-b106316bb17a
-- title:
--   Graph Blocks: exists adj of sconn
-- statement:
--   The Graph Blocks construction uses the exists adj of sconn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L301-L305
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L301-L305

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

theorem GraphBlocks.exists_adj_of_sconn {S : Set V} (hS : SConn G S) {v a : V} (hv : v ∈ S) (ha : a ∈ S)
    (hav : a ≠ v) : ∃ c ∈ S, G.Adj v c := by sorry
