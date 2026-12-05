-- Prove2me | Theorems.hex_96.hex_da.Thm_Nonadditivity_MaskIntersection_compose
-- name    : Nonadditivity.MaskIntersection.compose
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:19:30.914775+00:00
-- url     : https://prove2.me/theorems/96dacc32-2751-5912-9429-c0020731f86e
-- title:
--   Compose (Mask Intersection)
-- statement:
--   Applying two of the specified mask averages in sequence produces the channel associated with the intersection of their retained coordinate sets.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/MaskIntersection.lean#L42-L60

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



variable {d : Type*} [Fintype d] [Nonempty d] [DecidableEq d] {p m : ℕ} [NeZero p]
local notation "V" => Fin m → ZMod p

theorem Nonadditivity.MaskIntersection.compose (U : V → unitary (Matrix d d ℂ)) (W : V → Matrix d d ℂ)
    (hcard : Fintype.card V = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ * W j).trace = if i = j then (Fintype.card d : ℂ) else 0)
    (hconj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i * v i) • W v)
    (a b : Fin m → Bool) (ρ : DensityMatrix d) :
    (MaskAction.conditionalChannel a U).output ((MaskAction.conditionalChannel b U).output ρ) =
    (MaskAction.conditionalChannel (fun i => a i && b i) U).output ρ := by sorry
