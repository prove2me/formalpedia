-- Prove2me | Theorems.hex_e2.hex_88.Thm_SoberonConvexBody_BallCompactness_mem_compactConfigs
-- name    : SoberonConvexBody.BallCompactness.mem_compactConfigs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:58:15.663328+00:00
-- url     : https://prove2.me/theorems/e2881a6d-90b7-53d9-93b8-1ee768fc5dfd
-- title:
--   Ball Compactness: mem compact Configs
-- statement:
--   The Ball Compactness construction uses the mem compact Configs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallCompactness.lean#L182-L185
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallCompactness.lean#L182-L185

import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
import Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallCompactness
open Set MeasureTheory Filter
open scoped BigOperators Topology
open Tensors SphereGeometry BallLocal BallReflection

theorem SoberonConvexBody.BallCompactness.mem_compactConfigs (p : Param) :
    p ∈ compactConfigs ↔ UnitCfg (cfg p) ∧ forall i, |p.2 i| ≤ 2 := by sorry
