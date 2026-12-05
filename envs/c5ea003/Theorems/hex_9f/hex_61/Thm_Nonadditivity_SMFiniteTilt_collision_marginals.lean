-- Prove2me | Theorems.hex_9f.hex_61.Thm_Nonadditivity_SMFiniteTilt_collision_marginals
-- name    : Nonadditivity.SMFiniteTilt.collision_marginals
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:24:53.200869+00:00
-- url     : https://prove2.me/theorems/9f612b5b-627f-54f6-9511-3fd85f5b5ce3
-- title:
--   The normalized whitened collision law realizes all the singleton collision
-- statement:
--   The normalized whitened collision law realizes all the singleton collision
--   scores for the same physical twirl, including a singular reference spectrum.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMFiniteTiltLaw.lean#L50-L127

import Definitions.hex_4a.hex_56.Def_CapacityGap_Collision
import Definitions.hex_db.hex_11.Def_CapacityGap_SMFiniteTiltDefs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Base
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

/-! Normalization and single-coordinate marginals of the collision law.
All inverses below use the positive support of the reference state. -/

open Nonadditivity
open Nonadditivity.SMFiniteTilt
open Collision Channels Finset
open scoped Matrix MatrixOrder ComplexOrder

variable {m p : ℕ} [NeZero p]
local notation "V" => Fin m → ZMod p



variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "Mat" => Matrix d d ℂ

theorem Nonadditivity.SMFiniteTilt.collision_marginals (U : V → unitary Mat)
    (hm : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Mat)*(U z : Mat) = c • (U (y+z) : Mat))
    (ρ : Mat) (b : d → ℝ) (hb : ∀ i, 0 ≤ b i) (mass : ∑ i, b i = 1)
    (href : (KrausChannel.uniformUnitary U).map ρ = Matrix.diagonal (fun i => (b i:ℂ))) :
    let Z := Matrix.diagonal (fun i => (((Real.sqrt (b i))⁻¹ : ℝ):ℂ))
    let μ (y : V) := (Fintype.card V : ℝ)⁻¹ * (ρ * Z * translate U y ρ * Z).trace.re
    (∑ y, μ y) = 1 ∧ ∀ j, (∑ y, if y j=0 then μ y else 0) =
      relativeSquare b ((MaskAction.conditionalChannel (fun i => decide (i ∈ ({j}:Finset (Fin m)))) U).map ρ)/p := by sorry
