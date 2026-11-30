-- Prove2me | Theorems.hex_fd.hex_e9.Thm_SoberonConvexBody_Ellipsoid_ambientCharacter_sphere
-- name    : SoberonConvexBody.Ellipsoid.ambientCharacter_sphere
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:47:50.006917+00:00
-- url     : https://prove2.me/theorems/fde9f5b0-9d57-540b-89e6-c3a494f59291
-- title:
--   Ellipsoid: ambient Character sphere
-- statement:
--   The Ellipsoid construction uses the ambient Character sphere property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/AffineBall.lean#L28-L29
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/AffineBall.lean#L28-L29

import Definitions.hex_48.hex_bd.Def_SoberonConvexBody_EllipsoidExpansion
import Definitions.hex_0a.hex_1b.Def_SoberonConvexBody_PolarGeneral
import Definitions.hex_1a.hex_0e.Def_SoberonConvexBody_AffineBall
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Ellipsoid
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry NearIdentity

theorem SoberonConvexBody.Ellipsoid.ambientCharacter_sphere (I : Walsh4.Index) (u : UnitSphere) :
    ambientCharacter I (u : E4) = coordinateCharacter I u := by sorry

attribute [defeq] SoberonConvexBody.Ellipsoid.ambientCharacter_sphere
