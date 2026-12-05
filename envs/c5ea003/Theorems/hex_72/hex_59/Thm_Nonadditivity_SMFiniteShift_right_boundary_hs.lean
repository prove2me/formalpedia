-- Prove2me | Theorems.hex_72.hex_59.Thm_Nonadditivity_SMFiniteShift_right_boundary_hs
-- name    : Nonadditivity.SMFiniteShift.right_boundary_hs
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:24:46.238913+00:00
-- url     : https://prove2.me/theorems/7259995e-5b37-553e-8842-0033153d0cda
-- title:
--   Right-boundary estimate for the weighted quantum shift test
-- statement:
--   Right-boundary estimate for the weighted quantum shift test. Each of the
--   three phases is an arbitrary unitary. Only the tested factors are Hermitian.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMFiniteShiftRight.lean#L39-L85

import Definitions.hex_ad.hex_4d.Def_CapacityGap_SMFiniteShiftRight
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The Hilbert–Schmidt estimate on the right edge of the finite shift interpolation. -/

open Nonadditivity
open Nonadditivity.SMFiniteShift
open Affinity
open scoped Matrix MatrixOrder ComplexOrder InnerProductSpace

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem Nonadditivity.SMFiniteShift.right_boundary_hs (X P Y : Mat d)
    (hX : X.IsHermitian) (hP : P.IsHermitian) (hY : Y.IsHermitian) (mass : (X^2).trace.re = 1)
    (u v w : unitary (Mat d)) :
    ‖(X*(u:Mat d)*(v:Mat d)*P*Y*(w:Mat d)*Y*P*(v:Mat d)).trace‖ ≤
      Real.sqrt ((Y^2*P^2*Y^2*P^2).trace.re) := by sorry
