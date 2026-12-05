-- Prove2me | Definitions.hex_de.hex_96.Def_CapacityGap_UniformRadial
-- name    : CapacityGap_UniformRadial
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:58:08.134083+00:00
-- url     : https://prove2.me/theorems/de96bef3-1755-58c5-b327-16c3fe5451cc
-- title:
--   A uniform Weyl-moment event
-- statement:
--   At block size `2 k²`, an order-`2 k` trace and a grid of `2 k² + 1` points
--   control the radial moment simultaneously for all numbers of uses and input states.
--
--   Per-coordinate cost of the grid and of the single-block prefactor.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/UniformRadial.lean

import Definitions.hex_1b.hex_12.Def_CapacityGap_RandomMoment
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A uniform Weyl-moment event

At block size `2 k²`, an order-`2 k` trace and a grid of `2 k² + 1` points
control the radial moment simultaneously for all numbers of uses and input states.
-/

noncomputable section
namespace Nonadditivity.UniformRadial

open RandomForm RandomMoment
open scoped BigOperators Matrix Kronecker Matrix.Norms.L2Operator ComplexOrder













open Filter Topology





/-- Per-coordinate cost of the grid and of the single-block prefactor. -/
def slack (p k : ℕ) : ℝ := 2 * Real.log p / k + ((p : ℝ)-1) / (2*k^2 : ℕ)









end Nonadditivity.UniformRadial


