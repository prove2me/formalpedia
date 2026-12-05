-- Prove2me | Definitions.hex_ce.hex_37.Def_CapacityGap_BellDraw
-- name    : CapacityGap_BellDraw
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:57:54.637536+00:00
-- url     : https://prove2.me/theorems/ce37d4be-05e9-502b-876c-21320f94e5d6
-- title:
--   The physical draws themselves induce the uniform difference law in the Bell readout
-- statement:
--   The physical draws themselves induce the uniform difference law in the Bell readout.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/BellDraw.lean

import Definitions.hex_c2.hex_eb.Def_CapacityGap_BellReadout
import Definitions.hex_82.hex_43.Def_CapacityGap_MaskAction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The physical draws themselves induce the uniform difference law in the Bell readout. -/
noncomputable section
namespace Nonadditivity.BellDraw
open Finset
open scoped Classical
variable {p h m : ℕ} [NeZero p]



def draw {H : Fin m → Finset (ZMod p)} (e : ∀ i, Fin h ≃ ↥(H i)) (r : Fin m → Fin h) : Fin m → ZMod p := fun i => (e i (r i)).val





end Nonadditivity.BellDraw


