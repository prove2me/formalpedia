-- Prove2me | Theorems.hex_be.hex_a8.Thm_Nonadditivity_MaskIntersection_eq_of_coefficients
-- name    : Nonadditivity.MaskIntersection.eq_of_coefficients
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:19:31.044931+00:00
-- url     : https://prove2.me/theorems/bea8f4fc-15bf-5794-b367-a69398bc68d7
-- title:
--   Two matrices with identical coefficients on a complete trace-orthogonal operator family are equal
-- statement:
--   Two matrices with identical coefficients on a complete trace-orthogonal operator family are equal.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/MaskIntersection.lean#L10-L37

import Definitions.hex_82.hex_43.Def_CapacityGap_MaskAction
import Definitions.hex_11.hex_bf.Def_CapacityGap_Moment
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Nonadditivity.MaskedPurity
end Nonadditivity.MaskedPurity

/-! Composition of the physical erasures on a trace-orthogonal Weyl basis. -/

open Nonadditivity
open Channels Entropy
open scoped Matrix

theorem Nonadditivity.MaskIntersection.eq_of_coefficients {d V : Type*} [Fintype d] [Nonempty d] [DecidableEq d]
    [Fintype V] [Nonempty V] [DecidableEq V] (W : V → Matrix d d ℂ)
    (hcard : Fintype.card V = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ * W j).trace = if i = j then (Fintype.card d : ℂ) else 0)
    (X Y : Matrix d d ℂ) (h : ∀ i, (X * W i).trace = (Y * W i).trace) : X = Y := by sorry
