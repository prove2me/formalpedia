-- Prove2me | Definitions.hex_a8.hex_05.Def_CapacityGap_SMBinWidth
-- name    : CapacityGap_SMBinWidth
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:55:14.556232+00:00
-- url     : https://prove2.me/theorems/a805084a-2ab2-56e9-9a85-3a927000284e
-- title:
--   Explicit spectral-bin width in bits for the single-coordinate test of SM Lemma S9
-- statement:
--   Explicit spectral-bin width in bits for the single-coordinate test of SM Lemma S9.
--
--   Jensen remainder for the half moment of a log-ratio mismatch in bits. Born probability of the ordered eigenvalue pair of the restored and masked states. Centering by log₂ K gives the bit mismatch used in (S15). Pairs off positive support have zero Born mass under domination.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMBinWidth.lean

import Definitions.hex_53.hex_f0.Def_CapacityGap_Affinity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.ExponentialBounds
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

/-! Explicit spectral-bin width in bits for the single-coordinate test of SM Lemma S9. -/
noncomputable section
namespace Nonadditivity.SMBinWidth

/-- Jensen remainder for the half moment of a log-ratio mismatch in bits. -/
def defect (x : ℝ) := Real.exp (Real.log 2 * x / 2) - 1 - Real.log 2 * x / 2











open Affinity Entropy
open scoped MatrixOrder ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Born probability of the ordered eigenvalue pair of the restored and masked states. -/
def pairMass (a b : DensityMatrix d) (r : d × d) : ℝ :=
  a.weights r.1 * mix (basis a) (basis b) r.1 r.2



/-- Centering by log₂ K gives the bit mismatch used in (S15).
Pairs off positive support have zero Born mass under domination. -/
def mismatch (a b : DensityMatrix d) (K : ℝ) (r : d × d) : ℝ :=
  (Real.log (a.weights r.1) - Real.log (b.weights r.2) - Real.log K) / Real.log 2





end Nonadditivity.SMBinWidth


