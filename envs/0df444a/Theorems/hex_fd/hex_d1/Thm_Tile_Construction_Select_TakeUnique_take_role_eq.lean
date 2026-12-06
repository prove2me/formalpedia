-- Prove2me | Theorems.hex_fd.hex_d1.Thm_Tile_Construction_Select_TakeUnique_take_role_eq
-- name    : Tile.Construction.Select.TakeUnique.take_role_eq
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:28:28.454996+00:00
-- url     : https://prove2.me/theorems/fdd16e57-dbdf-53e1-a420-7a92b403155e
-- title:
--   Lemma take_role_eq (Select.TakeUnique)
-- statement:
--   Auxiliary lemma `Tile.Construction.Select.TakeUnique.take_role_eq` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Select.TakeUnique`). Source docstring: The registered role and choice of any such TAKE are the selection's. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/TakeUnique.lean#L233

import Definitions.hex_6a.hex_b2.Def_Tile_Construction_Intake_SourceSelection_grp
import Definitions.hex_40.hex_8b.Def_Tile_Construction_Take_PrimeRecognition
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Select.TakeUnique

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select (render_eq_rowF)

open Tile.Construction.Take.PrimeRecognition (HselTakePrefix CanonicalTakePrefix)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

theorem take_role_eq (cert : LineageCertificate code hcode hseed G alpha) {x : Position 2}
    {u : TileType 2 (GluePort code.Label)}
        (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    {o : cert.history.NonseedOccurrence} {r : SelectStationRole} {c : Option EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectStation r c)
    (htake : r.IsTake) (hodd : r.odd = false) (hsender : r.word.sender = x) :
    r = sel.role ∧ c = sel.choice := by sorry

end

end TakeUnique

end Select

end Construction

end Tile
