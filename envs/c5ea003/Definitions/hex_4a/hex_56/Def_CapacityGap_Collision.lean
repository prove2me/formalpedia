-- Prove2me | Definitions.hex_4a.hex_56.Def_CapacityGap_Collision
-- name    : CapacityGap_Collision
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:57:48.512142+00:00
-- url     : https://prove2.me/theorems/4a560c0e-4d56-5566-945b-7309a34dee94
-- title:
--   The common classical law for conditional collision scores
-- statement:
--   For positive `X`, the pointwise weights are Hilbert–Schmidt overlaps with
--   unitary translates of `X`. The same weights work for every coordinate
--   subgroup, including subgroups related by successive mask enlargements.
--
--   The collision score of a single whitened matrix in the conditional channel. The genuine unpinched conditional collision trace in a diagonal basis for b.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/Collision.lean

import Definitions.hex_82.hex_43.Def_CapacityGap_MaskAction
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

namespace Nonadditivity.AdjointPurity
end Nonadditivity.AdjointPurity

/-! # The common classical law for conditional collision scores

For positive `X`, the pointwise weights are Hilbert–Schmidt overlaps with
unitary translates of `X`. The same weights work for every coordinate
subgroup, including subgroups related by successive mask enlargements. -/

noncomputable section
namespace Nonadditivity.Collision
open Channels
open scoped Matrix ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]

def translate {G : Type*} (U : G → unitary (Matrix d d ℂ)) (y : G) (X : Matrix d d ℂ) :=
  (U y : Matrix d d ℂ) * X * (U y : Matrix d d ℂ)ᴴ









variable {p m : ℕ} [NeZero p]
local notation "V" => Fin m → ZMod p









end Nonadditivity.Collision

namespace Nonadditivity.Collision



variable {m : ℕ} {Y : Type*} [Fintype Y]





end Nonadditivity.Collision

namespace Nonadditivity.Collision
open scoped Matrix ComplexOrder

section MatrixSprinkling
variable {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
open Channels

/-- The collision score of a single whitened matrix in the conditional channel. -/
def maskScore (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (X : Matrix d d ℂ)
    (A : Finset (Fin m)) : ℝ :=
  let Y := (MaskAction.conditionalChannel (fun i => decide (i ∈ A)) U).map X
  (Y*Y).trace.re


end MatrixSprinkling

end Nonadditivity.Collision

namespace Nonadditivity.Collision
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator



















end Nonadditivity.Collision

namespace Nonadditivity.Collision



variable {d : Type*} [Fintype d]









end Nonadditivity.Collision

namespace Nonadditivity.Collision
open Channels
open scoped Matrix ComplexOrder
variable {d G : Type*} [Fintype d] [DecidableEq d] [Fintype G] [AddCommGroup G]







variable {p m : ℕ} [NeZero p]
local notation "V" => Fin m → ZMod p






end Nonadditivity.Collision

namespace Nonadditivity.Collision
open Channels
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator





variable {d : Type*} [Fintype d] [DecidableEq d]


















end Nonadditivity.Collision

namespace Nonadditivity.Collision
open Channels
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator



/-- The genuine unpinched conditional collision trace in a diagonal basis for b. -/
def relativeSquare {d : Type*} [Fintype d] [DecidableEq d] (b : d → ℝ) (γ : Matrix d d ℂ) : ℝ :=
  let R := Matrix.diagonal (fun i => (((Real.sqrt (Real.sqrt (b i)))⁻¹ : ℝ):ℂ))
  let H := R*γ*R
  (H*H).trace.re









end Nonadditivity.Collision


