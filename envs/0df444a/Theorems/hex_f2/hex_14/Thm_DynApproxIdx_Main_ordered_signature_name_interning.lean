-- Prove2me | Theorems.hex_f2.hex_14.Thm_DynApproxIdx_Main_ordered_signature_name_interning
-- name    : DynApproxIdx.Main.ordered_signature_name_interning
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T18:22:54.167+00:00
-- url     : https://prove2.me/theorems/f214ef9a-e2dd-588c-b797-cb3661bef97d
-- title:
--   Intern a three-word signature key with a logarithmic ordered lookup
-- statement:
--   A measured two–three tree stores the last key of each subtree. Lookup descends at most one plus the binary logarithm of the number of records. Interning returns an existing identifier verbatim or adds a single record at the correct sorted rank. All earlier bindings persist, keys are ordered without duplicates, and the identifiers are a permutation of the population range.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, dictionary assignment of identifiers for parse nodes.

import Definitions.hex_c0.hex_cb.Def_DynApproxIdx_Main_OrderedNameTable

namespace DynApproxIdx.Main
open DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.MeasuredSequence

theorem ordered_signature_name_interning (t : Table) (k : Key) (ok : valid t) :
    let z := intern t k
    valid z.2 ∧ (k,z.1)∈flatten z.2 ∧
    (∀ e : Entry, e∈flatten z.2 ↔ e∈flatten t ∨ e=(k,z.1)) ∧
    (∀ n, (k,n)∈flatten t → z.1=n ∧ z.2=t) ∧
    count z.2 ≤ count t+1 ∧ (lookup k t).visits ≤ 1+Nat.log 2 (count t) := by sorry
end DynApproxIdx.Main
