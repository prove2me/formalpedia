-- Prove2me | Theorems.hex_f8.hex_05.Thm_HsVirial_continuous_hardSpherePosition
-- name    : HsVirial.continuous_hardSpherePosition
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:23:35.518753+00:00
-- url     : https://prove2.me/theorems/f8055906-9a49-54f8-b347-58b33c1be3ba
-- title:
--   Hs Virial: continuous hard Sphere Position
-- statement:
--   The Hs Virial construction uses the continuous hard Sphere Position property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L71-L84
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L71-L84

import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Definitions.hex_42.hex_d1.Def_HardSphereNBC
set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.continuous_hardSpherePosition {k d : Nat} [NeZero k]
    (i : Fin k) :
    Continuous (hardSpherePosition (k := k) (d := d) · i) := by sorry
