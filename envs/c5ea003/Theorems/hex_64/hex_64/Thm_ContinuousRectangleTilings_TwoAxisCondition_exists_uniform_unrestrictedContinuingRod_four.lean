-- Prove2me | Theorems.hex_64.hex_64.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_uniform_unrestrictedContinuingRod_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_unrestrictedContinuingRod_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T12:51:43.426282+00:00
-- url     : https://prove2.me/theorems/64640a1d-8288-5306-8cee-8cc7893e39a0
-- title:
--   Positive enlargement of a continuing rod to a fixed mesh
-- statement:
--   For a four-dimensional palette satisfying the two-axis condition, there is an early size cutoff for enlarging a projected continuing rod to a fixed mesh. Under the stipulated periodic lengths, wall clearances and phase window, the output keeps the original rod inside the ambient box, meets the target phase, and positively tiles the extruded difference.
-- source:
--   Lean project Theorems/RectangleTilingsUniformUnrestrictedContinuingRod.lean, lines 90–324. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and contact geometry (lines 194–204).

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
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Fixed-mesh, positive enlargements of literal stationary rod footprints. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_unrestrictedContinuingRod_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    ∀ (mesh : ℕ), 0 < mesh → (M : ℕ) ∣ mesh →
    ∀ (A R : HalfOpenLatticeBox 3) (movie : Fin 4) (own target helper : Fin 3)
      (gridPhase : Site 3) (time : ℤ) (height : ℕ) (start finish phase : ℤ) (capDepth : ℕ),
    helper ≠ own → helper ≠ target →
    R.IsNestedIn A → (∀ j, (C : ℤ) ≤ R.upper j - R.lower j) →
    (M : ℤ) ∣ R.upper own - R.lower own → C ≤ height → (M : ℕ) ∣ height →
    (∀ j,
      (R.lower j = A.lower j ∨ (C : ℤ) ≤ R.lower j - A.lower j) ∧
      (R.upper j = A.upper j ∨ (C : ℤ) ≤ A.upper j - R.upper j)) →
    (((C + 3 * mesh : ℕ) : ℤ) ≤ R.lower helper - A.lower helper ∧
      ((C + 3 * mesh : ℕ) : ℤ) ≤ A.upper helper - R.upper helper) →
    (∀ j ≠ target, ((C + 3 * mesh : ℕ) : ℤ) ≤ R.lower j - A.lower j ∨
      ((C + 3 * mesh : ℕ) : ℤ) ≤ A.upper j - R.upper j) →
    A.lower helper < R.lower helper → R.upper helper < A.upper helper →
    A.lower target ≤ start → finish ≤ A.upper target → start ≤ finish →
    start ≡ phase [ZMOD (M : ℤ)] → finish ≡ phase [ZMOD (M : ℤ)] →
    2 * (((M : ℕ) * (C + 1) : ℕ) : ℤ) ≤ finish - start →
    start - A.lower target ≤ (capDepth : ℤ) → A.upper target - finish ≤ (capDepth : ℤ) →
    ∃ E : HalfOpenLatticeBox 3, R.IsNestedIn E ∧ E.IsNestedIn A ∧
      max start (E.lower target) ≡ phase [ZMOD (M : ℤ)] ∧
      min finish (E.upper target) ≡ phase [ZMOD (M : ℤ)] ∧
      (((E.upper target ≤ A.lower target ∨ start ≤ E.lower target) ∨
        E.lower target ≤ A.lower target ∧ start ≤ E.upper target)) ∧
      (((E.upper target ≤ finish ∨ A.upper target ≤ E.lower target) ∨
        E.lower target ≤ finish ∧ A.upper target ≤ E.upper target)) ∧
      ((M : ℤ) ∣ E.upper helper - E.lower helper) ∧
      (∀ j ≠ target,
        E.lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (gridPhase j) mesh ∧
        E.upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (gridPhase j) mesh ∧
        (A.lower j < E.lower j ∨ E.upper j < A.upper j)) ∧
      (∀ j, R.lower j - E.lower j < ((C + 3 * mesh + 2 * capDepth + (C + (M : ℕ)) + (M : ℕ) * (C + 1) : ℕ) : ℤ) ∧
        E.upper j - R.upper j < ((C + 3 * mesh + 2 * capDepth + (C + (M : ℕ)) + (M : ℕ) * (C + 1) : ℕ) : ℤ)) ∧
      FiniteRegionTiling P (extrudedRegion movie time height (E.finsetCells \ R.finsetCells)) ∧
      E.lower target < finish ∧ start < E.upper target := by sorry
