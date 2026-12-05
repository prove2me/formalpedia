-- Prove2me | Theorems.hex_7f.hex_b2.Thm_Nonadditivity_SMBinWidth_spectral_defect
-- name    : Nonadditivity.SMBinWidth.spectral_defect
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:23:15.739742+00:00
-- url     : https://prove2.me/theorems/7fb2cf4d-4522-5549-babc-8f143280c669
-- title:
--   Finite upper bound on the mean defect, directly from relative entropy
-- statement:
--   Finite upper bound on the mean defect, directly from relative entropy
--   and the sandwiched collision quantity, as in (S15).
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMBinWidth.lean#L120-L147

import Definitions.hex_a8.hex_05.Def_CapacityGap_SMBinWidth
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

open Nonadditivity
open Nonadditivity.SMBinWidth













open Affinity Entropy
open scoped MatrixOrder ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem Nonadditivity.SMBinWidth.spectral_defect (a b : DensityMatrix d) (K : ℝ) {M : ℝ} (hd : a.matrix ≤ M • b.matrix) :
    ∑ r, pairMass a b r * defect (mismatch a b K r) ≤
      Real.exp (-Real.log K/2) * Real.sqrt (collision a b) - 1 -
        (relativeEntropy a b - Real.log K)/2 := by sorry
