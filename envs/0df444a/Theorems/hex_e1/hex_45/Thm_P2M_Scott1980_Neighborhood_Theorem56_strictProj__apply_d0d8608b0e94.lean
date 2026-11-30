-- Prove2me | Theorems.hex_e1.hex_45.Thm_P2M_Scott1980_Neighborhood_Theorem56_strictProj__apply_d0d8608b0e94
-- name    : P2M_Scott1980_Neighborhood_Theorem56_strictProj__apply_d0d8608b0e94
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:15:58.541128+00:00
-- url     : https://prove2.me/theorems/e145cde5-e59c-5b59-a8b4-60d8b33b1f3f
-- title:
--   P2 M Scott1980 Neighborhood Theorem56 strict Proj  apply d0d8608b0e94: P2 M Scott1980 Neighborhood Theorem56 strict Proj  apply d0d8608b0e94
-- statement:
--   The P2 M Scott1980 Neighborhood Theorem56 strict Proj  apply d0d8608b0e94 construction uses the P2 M Scott1980 Neighborhood Theorem56 strict Proj  apply d0d8608b0e94 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem56.lean#L88-L93
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem56.lean#L88-L93

import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_86.hex_da.Def_Scott1980_Neighborhood_Theorem56
import Theorems.hex_05.hex_b6.Thm_Scott1980_Neighborhood_Example43_constLiftN_natElem
import Theorems.hex_b8.hex_2d.Thm_Scott1980_Neighborhood_Example43_predMap_bot
import Theorems.hex_cf.hex_38.Thm_Scott1980_Neighborhood_Example43_predMap_natElem_succ
import Theorems.hex_98.hex_0a.Thm_Scott1980_Neighborhood_Example43_predMap_natElem_zero
import Theorems.hex_ca.hex_85.Thm_Scott1980_Neighborhood_Example43_succMap_bot
import Theorems.hex_0e.hex_7e.Thm_Scott1980_Neighborhood_Example43_succMap_natElem
import Theorems.hex_ec.hex_79.Thm_Scott1980_Neighborhood_Example43_zeroMap_bot
import Theorems.hex_60.hex_4b.Thm_Scott1980_Neighborhood_Example43_zeroMap_natElem_succ
import Theorems.hex_9c.hex_6c.Thm_Scott1980_Neighborhood_Example43_zeroMap_natElem_zero

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Theorem56
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
open Scott1980.Neighborhood.Example43 (N natElem zeroElt succMap predMap zeroMap
  succMap_natElem succMap_bot predMap_natElem_succ predMap_natElem_zero predMap_bot
  zeroMap_natElem_zero zeroMap_natElem_succ zeroMap_bot constLiftN constLiftN_natElem)
open Scott1980.Neighborhood.Exercise326 (cond)

theorem P2M_Scott1980_Neighborhood_Theorem56_strictProj__apply_d0d8608b0e94 (x y : N.Element) :
    strictProj₀.toElementMap (pair x y) =
      (cond N).toElementMap (pair (zeroMap.toElementMap y) (pair x x)) := by sorry

alias «Scott1980».«Neighborhood».«Theorem56».«strictProj₀_apply» := P2M_Scott1980_Neighborhood_Theorem56_strictProj__apply_d0d8608b0e94
