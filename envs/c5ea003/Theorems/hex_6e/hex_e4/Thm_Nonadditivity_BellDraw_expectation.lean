-- Prove2me | Theorems.hex_6e.hex_e4.Thm_Nonadditivity_BellDraw_expectation
-- name    : Nonadditivity.BellDraw.expectation
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:02:17.732037+00:00
-- url     : https://prove2.me/theorems/6ee44006-7add-5109-a552-2a047cb1bc6c
-- title:
--   Expectation (Bell Draw)
-- statement:
--   Conditional on the mask, the expected value of a test function at the shifted Bell outcome is its average against the uniform law on the translated product of compatible noise lists.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/BellDraw.lean#L54-L76

import Definitions.hex_ce.hex_37.Def_CapacityGap_BellDraw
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

open Nonadditivity
open Nonadditivity.BellDraw
open Finset
open scoped Classical
variable {p h m : ℕ} [NeZero p]

theorem Nonadditivity.BellDraw.expectation (hh : 0<h) (b : Fin m → Bool) (H : Fin m → Finset (ZMod p)) (e : ∀ i,Fin h ≃ ↥(H i))
    (a : Fin m → ZMod p) (f : (Fin m → ZMod p) → ℂ) :
    (∑ y : Fin m → ZMod p, ∑ r : Fin m → Fin h, (((p:ℝ)^m)⁻¹*((h:ℝ)^m)⁻¹:ℝ) *
      f (a+MaskAction.erase b y-draw e r)) =
    ∑ w, (Bell.uniformOn (BellReadout.noiseSupport (fun i => (H i).map (Equiv.neg _).toEmbedding) b) (w-a):ℂ)*f w := by sorry
