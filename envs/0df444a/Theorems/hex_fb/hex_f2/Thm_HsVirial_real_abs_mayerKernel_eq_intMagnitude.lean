-- Prove2me | Theorems.hex_fb.hex_f2.Thm_HsVirial_real_abs_mayerKernel_eq_intMagnitude
-- name    : HsVirial.real_abs_mayerKernel_eq_intMagnitude
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:38:34.599295+00:00
-- url     : https://prove2.me/theorems/fbf2bcd9-d14a-5c3f-81d4-90a699b6905e
-- title:
--   Hs Virial: real abs mayer Kernel eq int Magnitude
-- statement:
--   The Hs Virial construction uses the real abs mayer Kernel eq int Magnitude property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L389-L393
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L389-L393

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

theorem HsVirial.real_abs_mayerKernel_eq_intMagnitude
    {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder (Sym2 V)]
    (x : Sym2 V → Bool) :
    |(mayerKernel x : ℝ)| = (mayerKernel x).natAbs := by sorry
