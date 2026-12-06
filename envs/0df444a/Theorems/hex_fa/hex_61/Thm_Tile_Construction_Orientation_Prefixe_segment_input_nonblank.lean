-- Prove2me | Theorems.hex_fa.hex_61.Thm_Tile_Construction_Orientation_Prefixe_segment_input_nonblank
-- name    : Tile.Construction.Orientation.Prefixe.segment_input_nonblank
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:31:41.574589+00:00
-- url     : https://prove2.me/theorems/fa61c794-3f73-4416-a33c-286a7f88da6a
-- title:
--   Lemma segment_input_nonblank (Orientation.Prefixe)
-- statement:
--   Auxiliary lemma `Tile.Construction.Orientation.Prefixe.segment_input_nonblank` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Orientation.Prefixe`). Source docstring: Original chronological input is nonblank for every authentic segment ordinal. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/Prefixe.lean#L197

import Definitions.hex_26.hex_65.Def_Tile_Construction_Passes_Out_OutgoingSource
import Definitions.hex_43.hex_22.Def_Tile_Construction_Prefix_SealReceivers_grp
import Init.Coe
import Init.Control.Reader
import Init.Control.StateRef
import Init.Data.BitVec.BasicAux
import Init.Data.Format.Basic
import Init.Data.Format.Instances
import Init.Data.Hashable
import Init.Data.Iterators.Combinators.FilterMap
import Init.Data.Iterators.Combinators.Monadic.FilterMap
import Init.Data.Iterators.PostconditionMonad
import Init.Data.Nat.Power2.Basic
import Init.Data.Option.BasicAux
import Init.Data.Ord.UInt
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import Init.Data.ToString.Name
import Init.Dynamic
import Init.Meta.Defs
import Init.SimpLemmas
import Init.System.IOError
import Init.System.ST
import Std.Data.DHashMap.Basic
import Std.Data.DHashMap.Internal.Defs
import Std.Data.DHashMap.Raw
import Std.Data.DHashMap.RawDef
import Std.Data.DTreeMap.Basic
import Std.Data.DTreeMap.Internal.Def
import Std.Data.DTreeMap.Internal.Operations
import Std.Data.DTreeMap.Internal.Queries
import Std.Data.HashMap.Basic
import Std.Data.TreeMap.Basic
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Orientation.Prefixe

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.stationPiece
  Tile.Construction.Prefix.EvenRoute.cell Tile.Construction.Prefix.EvenRoute.seg
      Tile.Construction.Prefix.EvenRoute.segStart

section Reader

open Tile.Construction.Prefix.ReaderSchedule (Edge ordinal out targetRole)

open Tile.Construction.Prefix.EvenReaderGeometry Tile.Construction.Prefix.EvenReaderRoute

end Reader

section Return

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (returnFirst)

end Return

theorem segment_input_nonblank (s : State) (b : Bool) (X : Seg) (i : Nat)
    (hi : i < (seg s b X).length) :
    (cell s b (segStart s b X + i)).2
      (inDir s b (segStart s b X + i)) ≠ none := by sorry

end Prefixe

end Orientation

end Construction

end Tile
