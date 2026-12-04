-- Prove2me | Theorems.hex_82.hex_14.Thm_ContinuousRectangleTilings_exists_nearWallRod_axisPadding
-- name    : ContinuousRectangleTilings.exists_nearWallRod_axisPadding
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T12:25:29.718477+00:00
-- url     : https://prove2.me/theorems/82146174-b6aa-5464-a57c-fb9e13c3c428
-- title:
--   Bounded near-wall rounding for a rod axis
-- statement:
--   Enlarge the rod along one axis to wall-trimmed grid cuts, retaining a nonspanning side. Each endpoint either stays fixed or grows outward by at least the cutoff, and the growth is less than the cutoff plus three meshes.
-- source:
--   Lean project Theorems/RectangleTilingsNearWallRodPadding.lean, lines 16–92. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

/-! A long continuing side may have only fixed early clearance at one
wall. Absorb that endpoint into the literal wall, and round only the
late-far endpoint to the selected grid. Added nonempty slabs keep the
early filling cutoff, and the original raw side is never moved.
-/

set_option autoImplicit false
set_option maxHeartbeats 7500000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.exists_nearWallRod_axisPadding {d : ℕ} (A R : HalfOpenLatticeBox d)
    (j : Fin d) (phase : ℤ) (mesh cutoff : ℕ) (hMesh : 0 < mesh) (hR : R.IsNestedIn A)
    (hLower : R.lower j = A.lower j ∨ (cutoff : ℤ) ≤ R.lower j - A.lower j)
    (hUpper : R.upper j = A.upper j ∨ (cutoff : ℤ) ≤ A.upper j - R.upper j)
    (hFar : ((cutoff + 3 * mesh : ℕ) : ℤ) ≤ R.lower j - A.lower j ∨
      ((cutoff + 3 * mesh : ℕ) : ℤ) ≤ A.upper j - R.upper j) :
    ∃ lo hi : ℤ, let E := R.axisSlab j lo hi
      R.IsNestedIn E ∧ E.IsNestedIn A ∧
      (lo = R.lower j ∨ (cutoff : ℤ) ≤ R.lower j - lo) ∧
      (hi = R.upper j ∨ (cutoff : ℤ) ≤ hi - R.upper j) ∧
      R.lower j - lo < ((cutoff + 3 * mesh : ℕ) : ℤ) ∧
      hi - R.upper j < ((cutoff + 3 * mesh : ℕ) : ℤ) ∧
      lo ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) phase mesh ∧
      hi ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) phase mesh ∧
      (A.lower j < lo ∨ hi < A.upper j) := by sorry
