-- Prove2me | Theorems.hex_e0.hex_59.Thm_TunnellMap_Examples41_sourceRoster_41_orbit_unique
-- name    : TunnellMap.Examples41.sourceRoster_41_orbit_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:24:03.863941+00:00
-- url     : https://prove2.me/theorems/e0596a61-cde6-585c-a912-9770dec4c9fd
-- title:
--   Examples41: source Roster 41 orbit unique
-- statement:
--   **Every residual source orbit is represented exactly once** by the four
--   entries of the roster.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L127-L131
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L127-L131

import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_a3.hex_a5.Def_TunnellMap_Examples41Deterministic
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.sourceRoster_41_orbit_unique (q : (bResidualInvolution 41).Orbit) :
    ∃! x : BResidual 41, x ∈ [s1, s2, s3, s4] ∧
      (bResidualInvolution 41).orbit x = q := by sorry
