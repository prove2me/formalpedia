-- Prove2me | Theorems.hex_6d.hex_aa.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_uniform_fixedMeshStationaryRod_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_fixedMeshStationaryRod_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T12:22:37.793661+00:00
-- url     : https://prove2.me/theorems/6daa7e2e-ac54-537c-a009-00adcd9b756d
-- title:
--   A positive fixed-mesh envelope for a stationary rod
-- statement:
--   Given a projected rod with one periodic side, a selected phase window and a compatible mesh, the theorem uniformly enlarges the rod to a nested stationary box. Transverse faces are either the original touching wall faces or the prescribed mesh phase. The clipped interval has the required period phase, and the added shell tiles over the stated extrusion.
-- source:
--   Lean project Theorems/RectangleTilingsFixedMeshStationaryRod.lean, lines 146–321. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and contact geometry (lines 194–204).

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
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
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

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_fixedMeshStationaryRod_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    ∀ (mesh : ℕ), 0 < mesh → (M : ℕ) ∣ mesh →
    ∀ (A R : HalfOpenLatticeBox 3) (movie : Fin 4) (own target helper : Fin 3)
      (gridPhase : Site 3) (time : ℤ) (height : ℕ) (start finish phase : ℤ),
    helper ≠ own → helper ≠ target →
    R.IsNestedIn A → (∀ j, (C : ℤ) ≤ R.upper j - R.lower j) →
    (M : ℤ) ∣ R.upper own - R.lower own → C ≤ height → (M : ℕ) ∣ height →
    (∀ j ≠ target,
      (R.lower j = A.lower j ∨ ((C + 3 * mesh : ℕ) : ℤ) ≤ R.lower j - A.lower j) ∧
      (R.upper j = A.upper j ∨ ((C + 3 * mesh : ℕ) : ℤ) ≤ A.upper j - R.upper j)) →
    A.lower helper < R.lower helper → R.upper helper < A.upper helper →
    A.lower target ≤ start → finish ≤ A.upper target → start ≤ finish →
    start ≡ phase [ZMOD (M : ℤ)] → finish ≡ phase [ZMOD (M : ℤ)] →
    R.lower target < finish → start < R.upper target →
    (R.lower target ≤ start ∨ ((C + (M : ℕ) : ℕ) : ℤ) ≤ R.lower target - start) →
    (finish ≤ R.upper target ∨ ((C + (M : ℕ) : ℕ) : ℤ) ≤ finish - R.upper target) →
    ∃ E : HalfOpenLatticeBox 3, R.IsNestedIn E ∧ E.IsNestedIn A ∧
      max start (E.lower target) ≡ phase [ZMOD (M : ℤ)] ∧
      min finish (E.upper target) ≡ phase [ZMOD (M : ℤ)] ∧
      (E.lower target < start → E.lower target = R.lower target) ∧
      (finish < E.upper target → E.upper target = R.upper target) ∧
      ((M : ℤ) ∣ E.upper helper - E.lower helper) ∧
      (∀ j ≠ target,
        (if R.lower j = A.lower j then E.lower j = A.lower j
          else E.lower j ≡ gridPhase j [ZMOD (mesh : ℤ)] ∧ (mesh : ℤ) ≤ E.lower j - A.lower j ∧
            (mesh : ℤ) ≤ A.upper j - E.lower j) ∧
        (if R.upper j = A.upper j then E.upper j = A.upper j
          else E.upper j ≡ gridPhase j [ZMOD (mesh : ℤ)] ∧ (mesh : ℤ) ≤ A.upper j - E.upper j ∧
            (mesh : ℤ) ≤ E.upper j - A.lower j)) ∧
      (∀ j, R.lower j - E.lower j < ((C + 2 * mesh : ℕ) : ℤ) ∧ E.upper j - R.upper j < ((C + 2 * mesh : ℕ) : ℤ)) ∧
      FiniteRegionTiling P (extrudedRegion movie time height (E.finsetCells \ R.finsetCells)) := by sorry
