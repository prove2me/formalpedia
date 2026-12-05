-- Prove2me | Definitions.hex_ad.hex_4d.Def_CapacityGap_SMFiniteShiftRight
-- name    : CapacityGap_SMFiniteShiftRight
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:55:23.142206+00:00
-- url     : https://prove2.me/theorems/ad4dff4c-3260-5139-aef3-ccb588daf491
-- title:
--   The Hilbert–Schmidt estimate on the right edge of the finite shift interpolation
-- statement:
--   The Hilbert–Schmidt estimate on the right edge of the finite shift interpolation.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMFiniteShiftRight.lean

import Definitions.hex_53.hex_f0.Def_CapacityGap_Affinity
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
noncomputable section
namespace Nonadditivity.SMFiniteShift
open Affinity
open scoped Matrix MatrixOrder ComplexOrder InnerProductSpace

variable {d : Type*} [Fintype d] [DecidableEq d]

 def hs (X : Mat d) : EuclideanSpace ℂ (d × d) := WithLp.toLp 2 (Flagged.bellAmplitude X)









end Nonadditivity.SMFiniteShift


