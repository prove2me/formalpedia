-- Prove2me | Theorems.hex_ee.hex_6c.Thm_HsVirial_graphNBC_zero_of_not_connected
-- name    : HsVirial.graphNBC_zero_of_not_connected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:37:52.844834+00:00
-- url     : https://prove2.me/theorems/ee6c040b-f0fd-5198-aa76-c19d7375b547
-- title:
--   Hs Virial: graph NBC zero of not connected
-- statement:
--   The Hs Virial construction uses the graph NBC zero of not connected property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L559-L570
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L559-L570

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Ring.Int
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Definitions.hex_e8.hex_d4.Def_MayerNBC
set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder (Sym2 V)]

theorem HsVirial.graphNBC_zero_of_not_connected {G : SimpleGraph V}
    (hG : ¬G.Connected) : NBC G = 0 := by sorry
