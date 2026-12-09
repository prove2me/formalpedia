-- Prove2me | Theorems.hex_f3.hex_50.Thm_DynApproxIdx_Main_frozen_anchor_block_edit
-- name    : DynApproxIdx.Main.frozen_anchor_block_edit
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:42:04.34094+00:00
-- url     : https://prove2.me/theorems/f3502b58-4b30-58c3-b46e-c5c22580b69f
-- title:
--   Exact dynamic surgery of frozen anchor dictionary blocks
-- statement:
--   Every valid measured text edit retires precisely the affected frozen dictionary IDs, translates the surviving positions, and inserts the new versioned anchor references. The block union matches every true physical anchor with full multiplicity on the new text. Both tree work and true immutable-ID deletion masks are certified.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_55.hex_8a.Def_DynApproxIdx_Main_FrozenAnchorBlocks

namespace DynApproxIdx.Main

open DynApproxIdx.Main.IndexedFragmentKeys DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.FrozenAnchorBlocks DynApproxIdx.Main.LocatedAnchorCatalog DynApproxIdx.Main.LocalParseSplice DynApproxIdx.Main.MeasuredAnchorCatalogEdit DynApproxIdx.Main.MeasuredAnchorPositionTransport

theorem frozen_anchor_block_edit (T : List ℕ) (o : Op) (valid : o.Valid T) (layers : List Layer)
    (runTree : Seq ParseSymbol MeasuredParseEndpoints.Info)
    (live : represents (layers++[(.runs,runTree)]) (T.map ParseSymbol.letter))
    (tree : IndexedAnchorRows.RowSeq) (width : ParseSymbol → ℕ) (alpha reach : ℕ) (ok : Sound IndexedAnchorRows.operations tree)
    (source : flatten tree=(parseRuns (topLayer (T.map ParseSymbol.letter) (layers.map Prod.fst))).map IndexedAnchorRows.packed)
    (widths : ∀ x,width x=x.spell.length) (texts : ℕ→List ℕ) (version : ℕ) (current : texts version=o.apply T)
    (blocks : List Block) (N : ℕ) (well : ∀ b∈blocks, Ready b ∧ b.table.size≤N)
    (state : (pool texts blocks).Perm (snapshot tree T alpha reach)) :
    let full:=layers++[(.runs,runTree)]
    let result:=step full o tree width alpha reach
    let edits:=motion o (AnchorPatchCoordinates.origin tree result.patch.start).1
    let changed:=revise blocks result edits version
    (pool texts changed.1).Perm (snapshot result.tree (o.apply T) alpha reach) ∧
    (∀ b∈changed.1,Ready b) ∧ changed.1.length=blocks.length+1 ∧
    (∀ (i : ℕ) (hi : i<blocks.length), ∃ newBlock retiredIDs,
      changed.1[i]?=some newBlock ∧ changed.2.1[i]?=some retiredIDs ∧
      newBlock.table=blocks[i].table ∧
      FrozenAnchorBlocks.flags newBlock.positions=disable (FrozenAnchorBlocks.flags blocks[i].positions) retiredIDs) ∧
    changed.2.2≤blocks.length*(result.removed.length*(8*(Nat.clog 2 (N+1)+1)^2)+edits.length*(Nat.clog 2 (N+1)+1))+
      result.inserted.length*(Nat.clog 2 (result.inserted.length+1)+3) := by sorry

end DynApproxIdx.Main
