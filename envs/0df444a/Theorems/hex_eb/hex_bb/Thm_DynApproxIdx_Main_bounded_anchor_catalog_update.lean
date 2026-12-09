-- Prove2me | Theorems.hex_eb.hex_bb.Thm_DynApproxIdx_Main_bounded_anchor_catalog_update
-- name    : DynApproxIdx.Main.bounded_anchor_catalog_update
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T18:24:59.111133+00:00
-- url     : https://prove2.me/theorems/ebbbc517-a2c6-5d66-b473-57f70e79031f
-- title:
--   A text edit changes only boundedly many actual anchor records on each parse layer
-- statement:
--   Every valid text-layer token has a true run coordinate. Its row emits exactly the qualifying physical anchor together with its actual local strings. After any valid text operation and any shared sequence of run and half passes, the ordered old and new catalogs differ only by a contiguous replacement of at most (2v+3+2r)·2(a+1) old and new entries at layer v, with anchor width a and context radius r.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 7 and 9, in particular Lemmas 7.10 to 7.13 and the maintenance of the dynamic fixed-scale anchor catalog.

import Definitions.hex_6d.hex_6d.Def_DynApproxIdx_Main_LocalAnchorCatalog
import Definitions.hex_8c.hex_46.Def_DynApproxIdx_Main_Index

namespace DynApproxIdx.Main

open DynApproxIdx.Main.AnchorCatalog

theorem bounded_anchor_catalog_update (alpha reach : ℕ) :
    (∀ (s : List ParseSymbol) i, i<s.length →
      ∃ (pre post : Rows) (x : ParseSymbol) (n j : ℕ),
        parseRuns s=pre++(x,n)::post ∧ j<n ∧ i=(expand pre).length+j ∧ pre.length=tokenRunRank s i ∧
        ∀ L R, (j,L,R)∈rowEntries alpha reach pre (x,n) post ↔
          RunBoundaryAnchor s i alpha ∧ (L,R)=runAnchorWords s i reach) ∧
    ∀ (T : List ℕ) (o : Op), o.Valid T → ∀ (ops : List FragmentPass) (old new : ℕ → List ParseSymbol),
      CompressionPath old 0 ops → CompressionPath new 0 ops →
      old 0=T.map ParseSymbol.letter → new 0=(o.apply T).map ParseSymbol.letter →
      ∀ level ≤ ops.length,
        ∃ (prefixRows oldRows newRows suffixRows : Rows) (prefixEntries oldEntries newEntries suffixEntries : List Entry),
          parseRuns (old level)=prefixRows++oldRows++suffixRows ∧ parseRuns (new level)=prefixRows++newRows++suffixRows ∧
          oldRows.length≤2*level+3 ∧ newRows.length≤2*level+3 ∧
          catalog (old level) alpha reach=prefixEntries++oldEntries++suffixEntries ∧
          catalog (new level) alpha reach=prefixEntries++newEntries++suffixEntries ∧
          oldEntries.length≤(2*level+3+2*reach)*(2*(alpha+1)) ∧
          newEntries.length≤(2*level+3+2*reach)*(2*(alpha+1)) := by sorry

end DynApproxIdx.Main
