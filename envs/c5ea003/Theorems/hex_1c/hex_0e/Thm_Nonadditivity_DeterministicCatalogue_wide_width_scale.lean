-- Prove2me | Theorems.hex_1c.hex_0e.Thm_Nonadditivity_DeterministicCatalogue_wide_width_scale
-- name    : Nonadditivity.DeterministicCatalogue.wide_width_scale
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:13:10.646383+00:00
-- url     : https://prove2.me/theorems/1c0e12d2-97c3-58da-8e48-2489579dfe1b
-- title:
--   The square-root and polynomial bounds used in the error estimates hold
-- statement:
--   The square-root and polynomial bounds used in the error estimates hold
--   uniformly over all the selected block widths.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/CatalogueWideWidths.lean#L108-L131

import Definitions.hex_32.hex_48.Def_CapacityGap_CatalogueSharpParameters
import Definitions.hex_c4.hex_0f.Def_CapacityGap_QualitativeWideParameters
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

/-! Explicit comparison between the two cutoffs and entropy margins in Theorem S16. -/

open Nonadditivity
open Nonadditivity.DeterministicCatalogue

theorem Nonadditivity.DeterministicCatalogue.wide_width_scale {p b : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ))
    (hb : 2*sharpHalfWidth p ≤ b) :
    (p:ℝ)*(Real.log p)^18 ≤ b ∧ p ≤ b ∧ 400 ≤ b := by sorry
