-- Prove2me | Theorems.hex_e0.hex_5a.Thm_TuranStability_ErdosSimonovits_ncard_symmDiff_le
-- name    : TuranStability.ErdosSimonovits.ncard_symmDiff_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:05:57.989256+00:00
-- url     : https://prove2.me/theorems/e05af3e9-38ef-5f67-8c9d-783b7a07f9ff
-- title:
--   Erdos Simonovits: ncard symm Diff le
-- statement:
--   Edit distance to `K` grows by at most the number of deleted edges when passing from a
--   subgraph `G'` to `G`.
--
--   Source: https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/StabilityGeneral.lean#L74-L92
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/StabilityGeneral.lean#L74-L92

module
public import Mathlib
public import Definitions.hex_3e.hex_64.Def_TuranStability_Furedi
public import Definitions.hex_25.hex_ed.Def_TuranStability_CliqueRemoval
public import Definitions.hex_bc.hex_ba.Def_TuranStability_Embedding
public import Definitions.hex_47.hex_5a.Def_TuranStability_StabilityGeneral
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open ErdosSimonovits

theorem TuranStability.ErdosSimonovits.ncard_symmDiff_le {W : Type*} [Finite W] {G G' : SimpleGraph W} (h : G' ≤ G)
    (K : SimpleGraph W) :
    (symmDiff G K).edgeSet.ncard ≤
      (symmDiff G' K).edgeSet.ncard + (G.edgeSet.ncard - G'.edgeSet.ncard) := by sorry

alias «ErdosSimonovits».«ncard_symmDiff_le» := TuranStability.ErdosSimonovits.ncard_symmDiff_le
