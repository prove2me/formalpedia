-- Prove2me | Theorems.hex_5d.hex_1d.Thm_Nonadditivity_ShiftTests_shift_test_packing
-- name    : Nonadditivity.ShiftTests.shift_test_packing
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:27:11.285171+00:00
-- url     : https://prove2.me/theorems/5d1daa08-267a-5b17-b8ff-e06a54027c5b
-- title:
--   If the original effects pack into H times the identity, each of the
-- statement:
--   If the original effects pack into H times the identity, each of the
--   new normalized tests is an effect and together they also pack into H I.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/ShiftTests.lean#L142-L189

import Definitions.hex_93.hex_07.Def_CapacityGap_ShiftTests
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The Fourier readout in Proposition 9. -/


open scoped Matrix Kronecker BigOperators ComplexConjugate ComplexOrder
open Nonadditivity
open Nonadditivity.ShiftTests

variable {M R X V G J : Type*} [Fintype M] [Fintype R] [Fintype X] [Fintype V]
    [AddCommGroup X]












open scoped MatrixOrder

theorem Nonadditivity.ShiftTests.shift_test_packing [DecidableEq M] (E : X → Matrix M M ℂ) (H : ℝ) (hH : 0 < H)
    (h0 : ∀ x, 0 ≤ E x) (h1 : ∀ x, E x ≤ 1) (hpack : (∑ x, E x) ≤ H • 1) :
    (∀ s, 0 ≤ H⁻¹ • shiftTest E s ∧ H⁻¹ • shiftTest E s ≤ 1) ∧
    (∑ s, H⁻¹ • shiftTest E s) ≤ H • 1 := by sorry
