-- Prove2me | Theorems.hex_f0.hex_8a.Thm_SoberonConvexBody_BallLocal_pair_gram_error
-- name    : SoberonConvexBody.BallLocal.pair_gram_error
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:52:09.595337+00:00
-- url     : https://prove2.me/theorems/f08a9e93-bc00-420c-ac42-2400c4926990
-- title:
--   Ball Local: pair gram error
-- statement:
--   The Ball Local construction uses the pair gram error property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallLocal.lean#L38-L54
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallLocal.lean#L38-L54

import Definitions.hex_1a.hex_0e.Def_SoberonConvexBody_AffineBall
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallLocal
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry NearIdentity Ellipsoid

theorem SoberonConvexBody.BallLocal.pair_gram_error (c : HyperplaneCfg) (q : Fin 4 -> E4) (hq : IsONFrame q)
    (e : E4 ≃ₗ[Real] E4) (he : forall x, e x = normalMap hq c.normal x)
    (d : Real) (hd : 0 ≤ d) (hn : forall i, norm (c.normal i-q i) ≤ d)
    (i j : Fin 4) (hij : i ≠ j) :
    |inner Real (c.normal i) (c.normal j)-(errorMatrix e i j+errorMatrix e j i)| ≤ d^2 := by sorry
