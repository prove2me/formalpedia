-- Prove2me | Theorems.hex_ff.hex_a4.Thm_Tile_Construction_Prefix_ReaderChainVacancy_q_chain_checked
-- name    : Tile.Construction.Prefix.ReaderChainVacancy.q_chain_checked
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T17:57:32.868663+00:00
-- url     : https://prove2.me/theorems/ffa48f6f-9c76-5155-8f70-8b2ee3927b87
-- title:
--   Lemma q_chain_checked (Prefix.ReaderChainVacancyData)
-- statement:
--   Auxiliary lemma `Tile.Construction.Prefix.ReaderChainVacancy.q_chain_checked` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Prefix.ReaderChainVacancyData`). Source docstring: Every Q6SER geometry misses every CHAIN template outside `qChainAllow`: one geometry at a time (`q_chain_g0` … `q_chain_g6`), each taken apart into its source links. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ReaderChainVacancyData.lean#L266

import Definitions.hex_46.hex_83.Def_Tile_Construction_Prefix_EvenStationForeign_grp
import Definitions.hex_9c.hex_1f.Def_Tile_Construction_Prefix_ReaderProbeLedgerSeparation
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderChainVacancy

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Passes.Declared

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader (q6serDriver)

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Reset

open Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Probe.RowFrame (rowOffset rowDriver rowParity)

open Tile.Construction.Probe.RowLedger (resetNeedAt resetScheduleAt)

open Tile.Construction.Probe.Word (probeWord rowWord val)

open Tile.Construction.Probe.RowReset (posCell pgCells)

open Tile.Construction.Probe.LedgerChainSeparation (frameCell)

open Tile.Construction.Prefix.ReaderProbeLedgerSeparation (resetClassCells)

open Tile.Construction.Probe.RowsAllCuts (initialVacantReserve)

open Tile.Construction.Prefix.ProbeTailDiagnosticInitialMaterial

open Tile.Construction.Prefix.ReaderChainMaterial

theorem q_chain_checked (g : Fin 7) (k : CKind) :
    sepX (fun d => !qChainAllow g k d) (qgCells g) (cellsK k) = true := by sorry

end ReaderChainVacancy

end Prefix

end Construction

end Tile
