-- Prove2me | Definitions.hex_93.hex_07.Def_CapacityGap_ShiftTests
-- name    : CapacityGap_ShiftTests
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:56:28.917048+00:00
-- url     : https://prove2.me/theorems/9307c5a3-6973-5882-b8ad-8bb68d8ccff6
-- title:
--   The Fourier readout in Proposition 9
-- statement:
--   The Fourier readout in Proposition 9.
--
--   The (unnormalized) binary test on the two copies of the memory.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/ShiftTests.lean

import Definitions.hex_e7.hex_ca.Def_CapacityGap_Flagged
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

noncomputable section
open scoped Matrix Kronecker BigOperators ComplexConjugate ComplexOrder
namespace Nonadditivity.ShiftTests

variable {M R X V G J : Type*} [Fintype M] [Fintype R] [Fintype X] [Fintype V]
    [AddCommGroup X]

/-- The (unnormalized) binary test on the two copies of the memory. -/
def shiftTest (E : X → Matrix M M ℂ) (s : X) : Matrix (M × M) (M × M) ℂ :=
  ∑ x, E (x+s) ⊗ₖ ((E x).map (starRingEnd ℂ))









section Packing
open scoped MatrixOrder













end Packing

end Nonadditivity.ShiftTests


