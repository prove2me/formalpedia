-- Prove2me | Definitions.hex_48.hex_ff.Def_CapacityGap_RandomForm
-- name    : CapacityGap_RandomForm
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:54:43.218691+00:00
-- url     : https://prove2.me/theorems/48ff3d48-bc53-5575-893c-93dd45b4dce8
-- title:
--   Uniform alternating forms and the Weyl phase of a word
-- statement:
--   An alternating form is sampled by independently choosing each strictly upper
--   triangular entry in `ZMod p`. The average phase of a fixed word is exactly the
--   indicator that every pair of its rows has vanishing signed pairing.
--
--   Coordinates specifying an alternating matrix in the given ordered basis. Evaluate the alternating matrix with upper triangular entries `J`. Signed pairing of two rows of the time-ordered word `W`.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/RandomForm.lean

import Definitions.hex_7a.hex_94.Def_CapacityGap_Enumerator
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-! # Uniform alternating forms and the Weyl phase of a word

An alternating form is sampled by independently choosing each strictly upper
triangular entry in `ZMod p`. The average phase of a fixed word is exactly the
indicator that every pair of its rows has vanishing signed pairing.
-/

noncomputable section
namespace Nonadditivity.RandomForm
open scoped BigOperators

variable {ι τ : Type*} [Fintype ι] [LinearOrder ι] [Fintype τ] [LinearOrder τ]

/-- Coordinates specifying an alternating matrix in the given ordered basis. -/
abbrev UpperPairs (ι : Type*) [LinearOrder ι] := {e : ι × ι // e.1 < e.2}

/-- Evaluate the alternating matrix with upper triangular entries `J`. -/
def alternating {K : Type*} [CommRing K] (J : UpperPairs ι → K) (v w : ι → K) : K :=
  ∑ e, J e * (v e.val.1 * w e.val.2 - v e.val.2 * w e.val.1)

/-- Signed pairing of two rows of the time-ordered word `W`. -/
def rowPairing {K : Type*} [CommRing K] (W : τ → ι → K) (e : UpperPairs ι) : K :=
  ∑ s, ∑ t, if s < t then W s e.val.1 * W t e.val.2 - W t e.val.1 * W s e.val.2 else 0

















end Nonadditivity.RandomForm


