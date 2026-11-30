-- Prove2me | Theorems.hex_fd.hex_54.Thm_Scott1982_InfoSys_ihom_obj_eq_exp
-- name    : Scott1982.InfoSys.ihom_obj_eq_exp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:25:02.176745+00:00
-- url     : https://prove2.me/theorems/fd549fc8-651c-579c-aa8f-f43904c95838
-- title:
--   Info Sys: ihom obj eq exp
-- statement:
--   The Mathlib exponential is Scott’s function space on objects.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid77.lean#L440-L442
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid77.lean#L440-L442

import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
import Definitions.hex_81.hex_d3.Def_Scott1982_Factoid65
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Adjunction.Basic
import Definitions.hex_c7.hex_f3.Def_Scott1982_Factoid77
set_option autoImplicit true
universe u
open Scott1982
open Scott1982.Constructive
open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open Scott1982.InfoSys
attribute [instance] InfoSysObj.decEq
open ApproximableMap

theorem Scott1982.InfoSys.ihom_obj_eq_exp (A B : InfoSysObj.{u}) :
    (ihom A).obj B = InfoSysObj.exp A B := by sorry
