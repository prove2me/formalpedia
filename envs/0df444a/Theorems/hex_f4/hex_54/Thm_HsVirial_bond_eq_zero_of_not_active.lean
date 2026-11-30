-- Prove2me | Theorems.hex_f4.hex_54.Thm_HsVirial_bond_eq_zero_of_not_active
-- name    : HsVirial.bond_eq_zero_of_not_active
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:37:33.438743+00:00
-- url     : https://prove2.me/theorems/f4545b3b-6976-51ef-9af3-1aaf8c326e3d
-- title:
--   Hs Virial: bond eq zero of not active
-- statement:
--   The Hs Virial construction uses the bond eq zero of not active property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L120-L123
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L120-L123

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
omit [DecidableEq V] [LinearOrder (Sym2 V)]

theorem HsVirial.bond_eq_zero_of_not_active {x : Sym2 V → Bool} {e : Sym2 V}
    (he : ¬ activeEdge x e) : bond x e = 0 := by sorry
