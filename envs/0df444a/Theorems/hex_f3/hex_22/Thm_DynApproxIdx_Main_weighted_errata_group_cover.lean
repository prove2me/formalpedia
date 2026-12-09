-- Prove2me | Theorems.hex_f3.hex_22.Thm_DynApproxIdx_Main_weighted_errata_group_cover
-- name    : DynApproxIdx.Main.weighted_errata_group_cover
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:51:34.95631+00:00
-- url     : https://prove2.me/theorems/f3226af9-b582-5d85-933c-295561d9b4b4
-- title:
--   Constructive weighted grouping for the subtrees of an errata-tree reference path
-- statement:
--   A positive-weight ordered list is organized in a ternary hierarchy about weighted median entries. The original items occur in order and each item of weight w at depth d satisfies w times two to the d at most the total weight. For every position the prefix preceding it is returned as at most 2d+1 ordered groups for some d with the same weight bound, and flattening these groups gives the exact prefix.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2. Cole, Gottlieb and Lewenstein, STOC 2004, Section 3 (weighted group hierarchy).

import Definitions.hex_6d.hex_7e.Def_DynApproxIdx_Main_WeightedErrataGroups

namespace DynApproxIdx.Main
open DynApproxIdx.Main.WeightedGroups

theorem weighted_errata_group_cover (xs : List Item) (pos : ∀ x∈xs, 0<x.2) :
    let t := build (Nat.log 2 (mass xs)+1) xs
    contents t=xs ∧ (depths t).map Prod.fst=xs ∧
    (∀ z∈depths t, z.1.2*2^z.2 ≤ mass xs) ∧
    ∀ i (hi : i<xs.length), (before t i).flatten=xs.take i ∧
      ∃ d : ℕ, (before t i).length ≤ 2*d+1 ∧ xs[i].2*2^d ≤ mass xs := by sorry
end DynApproxIdx.Main
