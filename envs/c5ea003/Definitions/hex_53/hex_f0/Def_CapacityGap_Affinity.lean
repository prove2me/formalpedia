-- Prove2me | Definitions.hex_53.hex_f0.Def_CapacityGap_Affinity
-- name    : CapacityGap_Affinity
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:22:53.276591+00:00
-- url     : https://prove2.me/theorems/53f0bf65-2aa4-5076-9399-a5e5b9e2ad40
-- title:
--   Spectral coordinates for finite-state entropy and affinity
-- statement:
--   For finite density matrices, choose orthonormal eigenbases and use their squared overlaps to weight eigenvalue pairs. These definitions give the matrix square root, logarithm, half moment, and collision quantity used in the entropy estimates for the mask channel.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/Affinity.lean

import Definitions.hex_e7.hex_ca.Def_CapacityGap_Flagged
import Definitions.hex_d5.hex_51.Def_Nonadditivity_ChannelExtensions
import Definitions.hex_91.hex_f2.Def_Nonadditivity_Channels
import Definitions.hex_e8.hex_a2.Def_Nonadditivity_Entropy
import Definitions.hex_a5.hex_20.Def_Nonadditivity_StateEnsembles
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

namespace Nonadditivity.AdjointPurity
end Nonadditivity.AdjointPurity

/-! Umegaki affinity and arbitrary binary acceptance effects in finite dimension. -/
noncomputable section
namespace Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator
open WithLp

variable {d : Type*} [Fintype d] [DecidableEq d]
abbrev Mat (d : Type*) := Matrix d d ℂ

abbrev basis (a : DensityMatrix d) := a.positive.isHermitian.eigenvectorUnitary

/-- A real-valued spectral multiplier in the physical eigenbasis. -/
def spectral (U : unitary (Mat d)) (f : d → ℝ) : Mat d :=
  Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal fun i => (f i : ℂ))

def root (a : DensityMatrix d) : Mat d := spectral (basis a) (fun i => Real.sqrt (a.weights i))
def logState (a : DensityMatrix d) : Mat d := spectral (basis a) (Real.log ∘ a.weights)
/-- Umegaki trace formula in nats; its use below requires support inclusion. -/
def relativeEntropy (a b : DensityMatrix d) : ℝ :=
  (a.matrix * (logState a - logState b)).trace.re









/-- The overlap of the two actual ONBs, including degeneracies as separate basis indices. -/
def mix (U V : unitary (Mat d)) (i j : d) : ℝ :=
  Complex.normSq (((star U * V : unitary (Mat d)) : Mat d) i j)












 def vec (A : Mat d) : EuclideanSpace ℂ (d × d) := toLp 2 (Flagged.bellAmplitude A)























/-- The Moore–Penrose inverse square root, assigning zero on the kernel. -/
def invRoot (b : DensityMatrix d) : Mat d :=
  spectral (basis b) (fun j => (Real.sqrt (b.weights j))⁻¹)

/-- The positive half moment of the log likelihood ratio under the
spectral-pair law of the two density matrices. -/
def halfMoment (a b : DensityMatrix d) : ℝ :=
  ∑ i, ∑ j, (a.weights i * mix (basis a) (basis b) i j) *
    Real.exp ((Real.log (a.weights i) - Real.log (b.weights j))/2)

/-- The order-two sandwiched collision quantity, finite on the supported
pair and with the inverse set to zero on zero eigenspaces. -/
def collision (a b : DensityMatrix d) : ℝ :=
  let B := root a * invRoot b * root a
  (B*B).trace.re





end Nonadditivity.Affinity


