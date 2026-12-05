-- Prove2me | Theorems.hex_d0.hex_a7.Thm_Nonadditivity_DeterministicEntropy_Physical_fixed_expectation
-- name    : Nonadditivity.DeterministicEntropy.Physical.fixed_expectation
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:15:33.979836+00:00
-- url     : https://prove2.me/theorems/d0a76f2c-84f2-5214-8564-9f8630cd11b0
-- title:
--   A fixed observable has the same expectation before and after the mask twirl
-- statement:
--   A fixed observable has the same expectation before and after the mask twirl.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/CatalogueSharpQuery.lean#L27-L58

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Definitions.hex_e1.hex_e4.Def_CapacityGap_QueryLaw
import Definitions.hex_4a.hex_42.Def_CapacityGap_SMFiniteOmittedLaw
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Nonadditivity.SMFiniteShift
end Nonadditivity.SMFiniteShift

/-! Normalized sampling of residual rows in a product of different good blocks. -/

open Nonadditivity
open Affinity Entropy Channels PhysicalSprinkling MaskDerivative SprinkledMask QueryAccounting Finset
open scoped Classical Matrix MatrixOrder ComplexOrder



variable {p N : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin N → Bool

omit [Nonempty d] in

theorem Nonadditivity.DeterministicEntropy.Physical.fixed_expectation (P : System p N d) (ρ : DensityMatrix d) (T : Mask) (E : Mat d)
    (fixed : (MaskAction.conditionalChannel T P.U).map E = E) :
    ((state P ρ T).matrix*E).trace = (ρ.matrix*E).trace := by sorry
