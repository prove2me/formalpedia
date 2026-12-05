-- Prove2me | Theorems.hex_23.hex_63.Thm_Nonadditivity_DeterministicCatalogue_wide_width_range
-- name    : Nonadditivity.DeterministicCatalogue.wide_width_range
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:12:50.626768+00:00
-- url     : https://prove2.me/theorems/23634313-26b0-56ca-9ab5-d2474074a8d7
-- title:
--   The formula with a ceiling makes the first eligible block width even
-- statement:
--   The formula with a ceiling makes the first eligible block width even.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/CatalogueWideWidths.lean#L73-L106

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

theorem Nonadditivity.DeterministicCatalogue.wide_width_range {p : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ)) :
    2*sharpHalfWidth p ≤ p^2+1 ∧ (p:ℝ)⁻¹ ≤ sharpShortfall p := by sorry
