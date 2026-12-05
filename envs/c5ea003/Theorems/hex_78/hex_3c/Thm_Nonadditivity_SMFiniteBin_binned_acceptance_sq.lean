-- Prove2me | Theorems.hex_78.hex_3c.Thm_Nonadditivity_SMFiniteBin_binned_acceptance_sq
-- name    : Nonadditivity.SMFiniteBin.binned_acceptance_sq
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:23:36.389133+00:00
-- url     : https://prove2.me/theorems/783c5c93-a4c6-55a1-9d73-7f990dca7a63
-- title:
--   The Born acceptance of the successive projector test is at least the
-- statement:
--   The Born acceptance of the successive projector test is at least the
--   square of the probability that a spectral pair has matching labels.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMFiniteBinEffect.lean#L55-L94

import Definitions.hex_47.hex_25.Def_CapacityGap_MaskWindow
import Definitions.hex_a8.hex_05.Def_CapacityGap_SMBinWidth
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Nonadditivity.FineWindow
end Nonadditivity.FineWindow

/-! Squared matched-bin probability and the resulting physical test effect. -/

open Nonadditivity
open Affinity Entropy Channels
open scoped Matrix ComplexOrder MatrixOrder
variable {d : Type*} [Fintype d] [DecidableEq d]
variable {L : Type*} [Fintype L] [DecidableEq L]

theorem Nonadditivity.SMFiniteBin.binned_acceptance_sq (a b : DensityMatrix d) (τ υ : ℝ → Option L) :
    (agreedMass a b τ υ)^2 ≤ (a.matrix*binnedEffect a b τ υ).trace.re := by sorry
