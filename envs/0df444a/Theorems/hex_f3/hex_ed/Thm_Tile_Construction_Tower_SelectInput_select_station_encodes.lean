-- Prove2me | Theorems.hex_f3.hex_ed.Thm_Tile_Construction_Tower_SelectInput_select_station_encodes
-- name    : Tile.Construction.Tower.SelectInput.select_station_encodes
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T16:29:57.837805+00:00
-- url     : https://prove2.me/theorems/f3ed7abf-f0e0-4839-993d-88c5b7d4d17a
-- title:
--   Lemma select_station_encodes (Tower.SelectInput)
-- statement:
--   Auxiliary lemma `Tile.Construction.Tower.SelectInput.select_station_encodes` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Tower.SelectInput`). Source docstring: The original registered SELECT source below the tower height encodes a row. Its receiver's original encoding comes from the existing chain facts; Q6 normalization transfers it to the unchanged SELECT word. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/SelectInput.lean#L22

import Definitions.hex_eb.hex_a1.Def_Tile_Construction_Tower_PositiveParent_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Tower.SelectInput

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.BirthChain

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem select_station_encodes (raw : RawSkeleton history) (n : Nat) (T : Tower raw n)
    (p : history.NonseedOccurrence) (hp : history.rank p < n)
    (role : SelectStationRole) (choice : Option EntryRef)
    (hs : (T.1 p hp).source = .selectStation role choice) :
    ∃ (a : Nat) (s : Fin 4), Tile.Construction.Select.Payload.Encodes code hcode
      (Tile.Construction.Model.Scale.widths code.tiles.length).1 role.word.bits a s := by sorry

end

end SelectInput

end Tower

end Construction

end Tile
