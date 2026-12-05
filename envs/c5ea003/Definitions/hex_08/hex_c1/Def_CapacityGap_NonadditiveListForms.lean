-- Prove2me | Definitions.hex_08.hex_c1.Def_CapacityGap_NonadditiveListForms
-- name    : CapacityGap_NonadditiveListForms
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:56:14.4673+00:00
-- url     : https://prove2.me/theorems/08c191b9-78e8-5802-bbf1-e946128af054
-- title:
--   Schur complements and principal minors of one fixed alternating form
-- statement:
--   Schur complements and principal minors of one fixed alternating form.
--
--   The residual query matrix for disjoint sets of queried, added and core coordinates. The determinant of the principal minor selected by a core.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/NonadditiveListForms.lean

import Definitions.hex_5d.hex_ee.Def_CapacityGap_SchurRectangle
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Sqrt
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! Schur complements and principal minors of one fixed alternating form. -/

noncomputable section
namespace Nonadditivity.NonadditiveList

open Finset SchurRectangle RandomForm
open scoped Classical Matrix

variable {p m : ℕ} [Fact p.Prime]

 abbrev coordinates (T : Finset (Fin m)) : Fin T.card ↪ Fin m :=
  (T.orderEmbOfFin rfl).toEmbedding

/-- The residual query matrix for disjoint sets of queried, added and core coordinates. -/
def residual (J : UpperPairs (Fin m) → ZMod p) (Q A T : Finset (Fin m)) :
    Matrix (Fin Q.card) (Fin A.card) (ZMod p) :=
  schur (Nonadditivity.NonadditiveList.coordinates Q) (Nonadditivity.NonadditiveList.coordinates A) (Nonadditivity.NonadditiveList.coordinates T) J

/-- The determinant of the principal minor selected by a core. -/
def coreDet (J : UpperPairs (Fin m) → ZMod p) (T : Finset (Fin m)) : ZMod p :=
  ((ChartCore.matrix J).submatrix (Nonadditivity.NonadditiveList.coordinates T) (Nonadditivity.NonadditiveList.coordinates T)).det

end Nonadditivity.NonadditiveList


