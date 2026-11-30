-- Prove2me | Theorems.hex_f4.hex_50.Thm_TypeDensity_SCongr_mono
-- name    : TypeDensity.SCongr.mono
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T13:31:55.015969+00:00
-- url     : https://prove2.me/theorems/f45015f5-548e-4dba-912c-f408edb803d0
-- title:
--   Congruence through degree `n` implies congruence through any `m ≤ n`.
-- statement:
--   Congruence through degree `n` implies congruence through any `m ≤ n`.
-- source:
--   TypeDensity/Reciprocity/Quantum.lean#L855-L857

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_e5.hex_23.Def_TypeDensity_Reciprocity_Defs
import Definitions.hex_8d.hex_8f.Def_TypeDensity_Reciprocity_Quantum
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Log
set_option autoImplicit false

open TypeDensity

theorem TypeDensity.SCongr.mono {n m : ℕ} {f g : Ser} (h : SCongr n f g) (hmn : m ≤ n) : SCongr m f g := by sorry
