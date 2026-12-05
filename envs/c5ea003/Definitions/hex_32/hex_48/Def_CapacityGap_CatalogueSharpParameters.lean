-- Prove2me | Definitions.hex_32.hex_48.Def_CapacityGap_CatalogueSharpParameters
-- name    : CapacityGap_CatalogueSharpParameters
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:56:12.054205+00:00
-- url     : https://prove2.me/theorems/324837fc-2078-5c39-8c58-b6e5f48d8b42
-- title:
--   Starting widths and entropy shortfall in Supplemental Theorem S16
-- statement:
--   Starting widths and entropy shortfall in Supplemental Theorem S16.
--
--   Shortfall s_p in bits per good coordinate. Half the least even width at least (128 ln(p)/s_p)². The simpler sufficient cutoff stated in the Letter.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/CatalogueSharpParameters.lean

import Definitions.hex_f5.hex_47.Def_CapacityGap_DeterministicCatalogueLayout
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

/-! Starting widths and entropy shortfall in Supplemental Theorem S16. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue

/-- Shortfall s_p in bits per good coordinate. -/
def sharpShortfall (p : ℕ) : ℝ := (Real.sqrt p * (10^6*Real.log p)^8)⁻¹

/-- Half the least even width at least (128 ln(p)/s_p)². -/
def sharpHalfWidth (p : ℕ) : ℕ := ⌈(128*Real.log p/sharpShortfall p)^2/2⌉₊

def sharpThresholdSize (p : ℕ) : ℕ := (period p (sharpHalfWidth p))^2

/-- The simpler sufficient cutoff stated in the Letter. -/
def letterThresholdSize (p : ℕ) : ℕ := (period p ((p^2+1)/2))^2

end Nonadditivity.DeterministicCatalogue


