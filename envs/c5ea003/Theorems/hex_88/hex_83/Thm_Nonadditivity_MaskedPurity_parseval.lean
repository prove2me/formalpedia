-- Prove2me | Theorems.hex_88.hex_83.Thm_Nonadditivity_MaskedPurity_parseval
-- name    : Nonadditivity.MaskedPurity.parseval
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:20:24.133599+00:00
-- url     : https://prove2.me/theorems/8883d388-182b-555b-bee4-746b2a1f9362
-- title:
--   Parseval for a full trace-orthogonal unitary error basis
-- statement:
--   Parseval for a full trace-orthogonal unitary error basis. It suffices to
--   assume the Gram identity and the cardinality.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/MaskedPurity.lean#L18-L56

import Definitions.hex_11.hex_bf.Def_CapacityGap_Moment
import Definitions.hex_de.hex_0f.Def_CapacityGap_Tilt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Conditional entropy of physical states from their surviving Weyl coefficients. -/

open Nonadditivity

open Entropy
open scoped Matrix ComplexConjugate ComplexOrder

variable {d V : Type*} [Fintype d] [Nonempty d] [DecidableEq d]
  [Fintype V] [Nonempty V] [DecidableEq V]

theorem Nonadditivity.MaskedPurity.parseval (W : V → Matrix d d ℂ)
    (hcard : Fintype.card V = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ * W j).trace = if i = j then (Fintype.card d : ℂ) else 0)
    (ρ : DensityMatrix d) :
    (Fintype.card d : ℝ) * ρ.purity = ∑ i, Complex.normSq (ρ.matrix * W i).trace := by sorry
