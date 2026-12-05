-- Prove2me | Definitions.hex_30.hex_84.Def_CapacityGap_WindowTests
-- name    : CapacityGap_WindowTests
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:58:05.252833+00:00
-- url     : https://prove2.me/theorems/308493c7-7e73-5589-ae2a-0193bcf6a153
-- title:
--   Spectral window tests from the pair law of finite, possibly singular density matrices
-- statement:
--   Spectral window tests from the pair law of finite, possibly singular density matrices.
--
--   The projector of a positive-eigenvalue window. A value tagged none lies outside the bins, allowing the kernel to be omitted. The matched-bin test on the original Hilbert space. Joint probability that the two measured eigenvalues occupy the same positive bin, in the actual spectral-pair law.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/WindowTests.lean

import Definitions.hex_53.hex_f0.Def_CapacityGap_Affinity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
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

/-! Spectral window tests from the pair law of finite, possibly singular density matrices. -/
noncomputable section
namespace Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder
variable {d : Type*} [Fintype d] [DecidableEq d]
variable {L : Type*} [Fintype L] [DecidableEq L]

 noncomputable def bit (τ : ℝ → Option L) (l : L) (x : ℝ) : ℝ :=
  if τ x = some l then 1 else 0

/-- The projector of a positive-eigenvalue window. A value tagged none lies
outside the bins, allowing the kernel to be omitted. -/
def window (a : DensityMatrix d) (τ : ℝ → Option L) (l : L) : Mat d :=
  spectral (basis a) (fun i => Nonadditivity.Affinity.bit τ l (a.weights i))















/-- The matched-bin test on the original Hilbert space. -/
def binnedEffect (a b : DensityMatrix d) (τ υ : ℝ → Option L) : Mat d :=
  ∑ l, window b υ l * window a τ l * window b υ l



 def binMass (a : DensityMatrix d) (τ : ℝ → Option L) (l : L) : Mat d :=
  spectral (basis a) (fun i => a.weights i * Nonadditivity.Affinity.bit τ l (a.weights i))





/-- Joint probability that the two measured eigenvalues occupy the same
positive bin, in the actual spectral-pair law. -/
def agreedMass (a b : DensityMatrix d) (τ υ : ℝ → Option L) : ℝ :=
  ∑ l, ∑ i, ∑ j, (a.weights i * Nonadditivity.Affinity.bit τ l (a.weights i)) * Nonadditivity.Affinity.bit υ l (b.weights j) *
      mix (basis a) (basis b) i j











open Channels





end Nonadditivity.Affinity


