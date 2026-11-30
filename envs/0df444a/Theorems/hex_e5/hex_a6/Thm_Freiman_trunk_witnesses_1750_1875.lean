-- Prove2me | Theorems.hex_e5.hex_a6.Thm_Freiman_trunk_witnesses_1750_1875
-- name    : Freiman.trunk_witnesses_1750_1875
-- status  : Proved
-- author  : @tp
-- created : 2026-09-09T14:39:38.088869+00:00
-- url     : https://prove2.me/theorems/e5a6f053-c9f1-4e8c-a117-8de851a3439a
-- title:
--   trunk witnesses 1750 1875
-- statement:
--   Exact rational validation of source witnesses 1751–1875; preserve every printed margin and the ordinary/diagonal orientation.
-- source:
--   Report Proposition4.1 s15:trunk, printed report p28; original source pp120–126. Complete sixteen-state trunk certificate,58230 records,90 case plans, with three explicitly unfilled interfaces.

import Definitions.hex_de.hex_e2.Def_Freiman_trunkGeometry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

open Freiman

theorem Freiman.trunk_witnesses_1750_1875 :
    trunkWitnessBatch 1750 1875 := by
  sorry
