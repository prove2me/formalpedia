-- Prove2me | Theorems.hex_e2.hex_13.Thm_Tile_Construction_Orientation_SelectBFReceiver_bf_star_fibre
-- name    : Tile.Construction.Orientation.SelectBFReceiver.bf_star_fibre
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:25:15.719546+00:00
-- url     : https://prove2.me/theorems/e2137fc5-d1ac-4cbe-9f8b-54555f586b47
-- title:
--   Lemma bf_star_fibre (Orientation.SelectBFReceiver)
-- statement:
--   Auxiliary lemma `Tile.Construction.Orientation.SelectBFReceiver.bf_star_fibre` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Orientation.SelectBFReceiver`). Source docstring: The exact repaired-stock transfer applies to every actual BF source face, including a BF launch. The subtraction by E is retained. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/SelectBFReceiver.lean#L115

import Definitions.hex_41.hex_8a.Def_Tile_Construction_Orientation_Projection_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectBFReceiver

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select (Label PTile)

open Tile.Construction.Family.SelectSpelling (spell)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Labels.SelExhaustion (σk σk_symm DigitBF)

open Tile.Construction.Orientation.SelectKeyedFibre (renderKeyed)

open Tile.Construction.Orientation.SelectKeyedClassifier (Receiver queryLabel)

open Tile.Construction.Family.SelectKeyedRoute (Key Port Index)

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Select.Select.Data.stock Tile.Construction.Select.Select.Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem bf_star_fibre (k : Fin 4) (idx : Index) (e : Direction 3) (p : Port)
    (h : Tile.Construction.Family.SelectKeyedRoute.sourceFaces idx.role e = some p)
    (hLd : DigitBF k (queryLabel k idx.parity idx.key p)) :
    starInventory.fibre (σk k e).opposite (some (queryLabel k idx.parity idx.key p)) =
      Tile.Construction.Labels.Inventory.r5Inventory.fibre (σk k e).opposite
        (some (queryLabel k idx.parity idx.key p)) \ E := by sorry

end SelectBFReceiver

end Orientation

end Construction

end Tile
