-- Prove2me | Theorems.hex_e5.hex_96.Thm_HsVirial_walkEdgeFinset_subset_graphEdgeFinset
-- name    : HsVirial.walkEdgeFinset_subset_graphEdgeFinset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:17:36.676801+00:00
-- url     : https://prove2.me/theorems/e59697ca-f708-5c81-bca9-26ebc613b902
-- title:
--   Hs Virial: walk Edge Finset subset graph Edge Finset
-- statement:
--   The Hs Virial construction uses the walk Edge Finset subset graph Edge Finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L54-L60
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L54-L60

import Definitions.hex_e0.hex_b0.Def_NBCMatroid
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_31.hex_4c.Def_NBCGraph
set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem HsVirial.walkEdgeFinset_subset_graphEdgeFinset {G : SimpleGraph V} {v : V}
    {c : G.Walk v v} :
    cycleEdgeFinset c ⊆ graphEdgeFinset G := by sorry
