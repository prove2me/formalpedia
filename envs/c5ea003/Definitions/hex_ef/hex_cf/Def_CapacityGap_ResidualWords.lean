-- Prove2me | Definitions.hex_ef.hex_cf.Def_CapacityGap_ResidualWords
-- name    : CapacityGap_ResidualWords
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:00:37.533439+00:00
-- url     : https://prove2.me/theorems/efcf3bda-8ea6-5c6d-af83-51de72483af7
-- title:
--   The residual-register labels coincide with the classical Schur words and fresh queries
-- statement:
--   The residual-register labels coincide with the classical Schur words and fresh queries.
--
--   The tested conjugation is the query's displacement in the residual factor.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/ResidualWords.lean

import Definitions.hex_c5.hex_72.Def_CapacityGap_MaskWords
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The residual-register labels coincide with the classical Schur words and fresh queries. -/
noncomputable section
namespace Nonadditivity.ResidualWords
open Finset RandomForm SchurProjection ChartWords
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {I S A Q : Type*} [Fintype I] [LinearOrder I]
  [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
variable (J : UpperPairs I → ZMod p) (core : S ↪ I) (col : A ↪ I)
  (disjoint : ∀ s a, core s≠col a) (hi : IsUnit ((ChartCore.matrix J).submatrix core core).det)



/-- The tested conjugation is the query's displacement in the residual factor. -/
def query (i : I) : (ChartCore.matrix J).toBilin'.orthogonal (coreSpan core) :=
  ⟨projected J core i,projected_mem J core hi i⟩





end Nonadditivity.ResidualWords


