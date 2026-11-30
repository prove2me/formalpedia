-- Prove2me | Theorems.hex_ea.hex_a0.Thm_HsVirial_hardSphereActiveExact_mk
-- name    : HsVirial.hardSphereActiveExact_mk
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:23:28.957851+00:00
-- url     : https://prove2.me/theorems/eaa0a043-95d3-5ac4-af0b-e47a8e000798
-- title:
--   Hs Virial: hard Sphere Active Exact mk
-- statement:
--   The Hs Virial construction uses the hard Sphere Active Exact mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L96-L100
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L96-L100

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

theorem HsVirial.hardSphereActiveExact_mk {k d : Nat} [NeZero k]
    (r : HardSphereConfiguration k d) (i j : Fin k) :
    hardSphereActiveExact r s(i, j) =
      decide (‖hardSpherePosition r i - hardSpherePosition r j‖ < (1 : ℝ)) := by sorry

attribute [defeq] HsVirial.hardSphereActiveExact_mk
