-- Prove2me | Theorems.hex_0f.hex_87.Thm_ContinuousRectangleTilings_HalfOpenLatticeBox_exists_nativeFullPhaseEnclosure
-- name    : ContinuousRectangleTilings.HalfOpenLatticeBox.exists_nativeFullPhaseEnclosure
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T10:19:05.47419+00:00
-- url     : https://prove2.me/theorems/0f8709f5-05d7-5f55-8065-19064b60ab51
-- title:
--   A native full-phase enclosure with literal normal ends
-- statement:
--   Given a nested physical box with transverse clearance, nonspanning transverse intervals and a positive mesh, the theorem enlarges it to a nested phase enclosure. The original normal interval is unchanged, and the transverse endpoints preserve contacts or lie on the wall-trimmed grid with the required padding and remaining wall margins.
-- source:
--   Lean project Theorems/RectangleTilingsNativeFullPhaseEnclosures.lean, lines 12–119. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and local geometry (lines 194–204).

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The full native enclosure uses the common lateral phase, retains its
normal endpoints and gives each interior face its actual specified pad. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.HalfOpenLatticeBox.exists_nativeFullPhaseEnclosure (A R : HalfOpenLatticeBox 3)
    (phase : Site 3) (mesh pad rim : ℕ) (hMesh : 0 < mesh) (hPad : mesh ≤ pad) (hRim : 2 * mesh ≤ rim)
    (hR : R.IsNestedIn A)
    (hNonspan : ∀ j ≠ (0 : Fin 3), R.lower j ≠ A.lower j ∨ R.upper j ≠ A.upper j)
    (hWalls : ∀ j ≠ (0 : Fin 3),
      (R.lower j = A.lower j ∨ ((pad + mesh + rim : ℕ) : ℤ) ≤ R.lower j - A.lower j) ∧
      (R.upper j = A.upper j ∨ ((pad + mesh + rim : ℕ) : ℤ) ≤ A.upper j - R.upper j)) :
    ∃ E : HalfOpenLatticeBox 3, ∃ outerCorner : Fin 2 → Bool,
      R.IsNestedIn E ∧ E.IsNestedIn A ∧
      E.lower 0 = R.lower 0 ∧ E.upper 0 = R.upper 0 ∧
      (∀ j, R.lower j - E.lower j < ((pad + mesh : ℕ) : ℤ) ∧
        E.upper j - R.upper j < ((pad + mesh : ℕ) : ℤ)) ∧
      (∀ j : Fin 2, let k := Fin.succ j
        (if R.lower k = A.lower k then E.lower k = R.lower k else (pad : ℤ) ≤ R.lower k - E.lower k) ∧
        (if R.upper k = A.upper k then E.upper k = R.upper k else (pad : ℤ) ≤ E.upper k - R.upper k) ∧
        (E.lower k = A.lower k ∨ (rim : ℤ) ≤ E.lower k - A.lower k) ∧
        (E.upper k = A.upper k ∨ (rim : ℤ) ≤ A.upper k - E.upper k) ∧
        E.lower k ∈ wallTrimmedGridCuts (A.lower k) (A.upper k) (phase k) mesh ∧
        E.upper k ∈ wallTrimmedGridCuts (A.lower k) (A.upper k) (phase k) mesh ∧
        (if outerCorner j then E.lower k + (pad : ℤ) ≤ R.lower k
          else R.upper k + (pad : ℤ) ≤ E.upper k) ∧
        R.upper k - R.lower k + (pad : ℤ) ≤ E.upper k - E.lower k) := by sorry
