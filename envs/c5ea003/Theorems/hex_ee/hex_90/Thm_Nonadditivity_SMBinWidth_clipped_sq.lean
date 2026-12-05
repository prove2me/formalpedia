-- Prove2me | Theorems.hex_ee.hex_90.Thm_Nonadditivity_SMBinWidth_clipped_sq
-- name    : Nonadditivity.SMBinWidth.clipped_sq
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:22:55.389173+00:00
-- url     : https://prove2.me/theorems/ee9025a8-49df-5ef5-a399-0b7cb0a2e83f
-- title:
--   Global clipped quadratic lower bound, including the negative tail
-- statement:
--   Global clipped quadratic lower bound, including the negative tail.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMBinWidth.lean#L31-L49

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

theorem Nonadditivity.SMBinWidth.clipped_sq (x : ℝ) : (min |x| 1)^2 ≤ 25 * defect x := by sorry
