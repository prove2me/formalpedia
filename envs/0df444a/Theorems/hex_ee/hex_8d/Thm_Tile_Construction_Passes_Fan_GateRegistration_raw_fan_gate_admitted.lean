-- Prove2me | Theorems.hex_ee.hex_8d.Thm_Tile_Construction_Passes_Fan_GateRegistration_raw_fan_gate_admitted
-- name    : Tile.Construction.Passes.Fan.GateRegistration.raw_fan_gate_admitted
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:13:25.633972+00:00
-- url     : https://prove2.me/theorems/ee8dd0f2-fac1-50e5-b7b6-1ee7de61de96
-- title:
--   Lemma raw_fan_gate_admitted (Passes.Fan.GateRegistration)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Fan.GateRegistration.raw_fan_gate_admitted` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Fan.GateRegistration`). Source docstring: Complete original FAN-gate admission with no caller receiver, input, row, word or handoff hypothesis. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/GateRegistration.lean#L267

import Definitions.hex_15.hex_6b.Def_Tile_Construction_Select_SeamLifts
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.GateRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

theorem raw_fan_gate_admitted (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Dispatch.Occurrence) (registered : (prevOf T c hc a ha).source=.dispatch r)
    (root : Dispatch.Root) (live : root.fanFinalState=.done) (bay : Bay)
    (source : r.source=.fanGate root live bay) : Admitted raw c (prevOf T c hc) := by sorry

end

end GateRegistration

end Fan

end Passes

end Construction

end Tile
