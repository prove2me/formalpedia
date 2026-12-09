-- Prove2me | Theorems.hex_e2.hex_06.Thm_DynApproxIdx_Main_indexed_named_fragment_lce
-- name    : DynApproxIdx.Main.indexed_named_fragment_lce
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T17:16:46.065814+00:00
-- url     : https://prove2.me/theorems/e206a276-6ba7-513e-b1b8-d53bf5c70f0c
-- title:
--   Exact suffix LCE using logarithmically many integer fragment-key comparisons
-- statement:
--   A shared finite symbol vocabulary encodes any two indexed strings into integer tables. Binary search computes the exact suffix LCP with at most ceil(log2(N+1)) comparisons. Every compared integer key has at most twice the parse height plus the top layer size entries. The vocabulary may be reused across any number of strings.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, context-independent substring covers used for comparisons of indexed text or pattern fragments.

import Definitions.hex_13.hex_7f.Def_DynApproxIdx_Main_NamedFragmentLCE

namespace DynApproxIdx.Main
open DynApproxIdx.Main.IndexedFragmentKeys DynApproxIdx.Main.NamedFragmentLCE DynApproxIdx.Main.TerminalPrefixSearch DynApproxIdx.Main.ErrataDivergence

theorem indexed_named_fragment_lce (ops : List FragmentPass) (a b : Word) (l r : ℕ)
    (al : l≤a.length) (br : r≤b.length) (names : List ParseSymbol)
    (coversA : ∀ s∈symbols (build (a.map ParseSymbol.letter) ops), s∈names)
    (coversB : ∀ s∈symbols (build (b.map ParseSymbol.letter) ops), s∈names) :
    let ia := build (a.map ParseSymbol.letter) ops
    let ib := build (b.map ParseSymbol.letter) ops
    let A := encode names ia
    let B := encode names ib
    let N := min (a.length-l) (b.length-r)
    let ans := search A B l r N
    ans.1=lcp (a.drop l) (b.drop r) ∧ ans.2.length ≤ Nat.clog 2 (N+1) ∧
    (∀ i∈ans.2, i<N ∧
      (readKey A l (l+i+1)).length ≤ 2*ops.length+(topLayer (a.map ParseSymbol.letter) ops).length ∧
      (readKey B r (r+i+1)).length ≤ 2*ops.length+(topLayer (b.map ParseSymbol.letter) ops).length) ∧
    (∀ t≤N, readKey A l (l+t)=readKey B r (r+t) ↔ (a.drop l).take t=(b.drop r).take t) := by sorry
end DynApproxIdx.Main
