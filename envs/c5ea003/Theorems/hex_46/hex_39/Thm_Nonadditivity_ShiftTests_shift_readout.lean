-- Prove2me | Theorems.hex_46.hex_39.Thm_Nonadditivity_ShiftTests_shift_readout
-- name    : Nonadditivity.ShiftTests.shift_readout
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:26:57.30491+00:00
-- url     : https://prove2.me/theorems/463957b5-1883-536c-a32c-52ea708c2cfe
-- title:
--   In the Fourier expansion of the square root of the enlarged state, the
-- statement:
--   In the Fourier expansion of the square root of the enlarged state, the
--   quadratic trace of the local effect is the sum of its commutator-shift tests
--   on the two-copy memory. Here the spectral projections have ordinary trace r.
--   Both sides are unnormalized, so subnormalized vectors are allowed.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/ShiftTests.lean#L70-L105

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

theorem Nonadditivity.ShiftTests.shift_readout [Fintype J] [AddCommGroup G] [DecidableEq G]
    [DecidableEq R] [DecidableEq X]
    (W : G → unitary (Matrix R R ℂ)) (φ : G → G → ℂ)
    (hmul : ∀ a b, (W a : Matrix R R ℂ) * W b = φ a b • (W (a+b) : Matrix R R ℂ))
    (hadj : ∀ a, ((W a : Matrix R R ℂ))ᴴ = W (-a))
    (htr : ∀ a, a ≠ 0 → (W a : Matrix R R ℂ).trace = 0)
    (label : V → G) (axis : J → G) (separate : ∀ v w j, -label v + label w + axis j = 0 → v = w)
    (D : X → Matrix R R ℂ) (c : X → J → ℂ)
    (hD : ∀ x, D x = ∑ j, c x j • (W (axis j) : Matrix R R ℂ))
    (s : V → X) (r : ℂ)
    (hmove : ∀ w x, (W (label w) : Matrix R R ℂ) * D x = D (x+s w) * W (label w))
    (hproj : ∀ x y, D x * D y = if x=y then D y else 0)
    (hr : ∀ x, (D x).trace = r)
    (C : V → Matrix M M ℂ) (E : X → Matrix M M ℂ) (hE : ∀ x, (E x).IsHermitian) :
    let B := ∑ w, C w ⊗ₖ (W (label w) : Matrix R R ℂ)
    let P := ∑ x, E x ⊗ₖ D x
    (Bᴴ * P * B * P).trace = r * ∑ w, ∑ i, star (Flagged.bellAmplitude (C w) i) *
      (shiftTest E (s w) *ᵥ Flagged.bellAmplitude (C w)) i := by sorry
