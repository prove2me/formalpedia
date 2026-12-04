-- Prove2me | Theorems.hex_9b.hex_67.Thm_ContinuousRectangleTilings_ScheduledRunFootprint_exists_portPacket_of_split_upperExports
-- name    : ContinuousRectangleTilings.ScheduledRunFootprint.exists_portPacket_of_split_upperExports
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T12:02:39.356267+00:00
-- url     : https://prove2.me/theorems/9b67d1d5-58de-5291-a8fb-5c3afd81c26d
-- title:
--   Scheduled run packet from two separated upper exports
-- statement:
--   Two positive exports of adjacent periodic segments give one scheduled upper packet for the original run footprint. The result retains the exact scheduled reserve, with port keys in bijection with the two segment families, the required endpoint buffers and a transverse gap between the groups.
-- source:
--   Lean project Theorems/RectangleTilingsSplitScheduledRunPacket.lean, lines 16–129. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_03.hex_06.Def_RectangleTilingsSplitLongRunExport
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Install the split source outlets on the already chosen whole run
reserve. The movie keeps a single physical room at the original band. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

section
namespace ContinuousRectangleTilings.ScheduledRunFootprint
end ContinuousRectangleTilings.ScheduledRunFootprint
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ScheduledRunFootprint

open scoped Classical

theorem ContinuousRectangleTilings.ScheduledRunFootprint.exists_portPacket_of_split_upperExports
    {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4}
    {movie normal : Fin 4} {M bottom top expansion a K : ℕ} {band : EventInterval}
    (F : ScheduledRunFootprint A B movie normal M bottom top expansion band)
    (exit : Fin 3) (hExit : normal.succAbove exit = movie)
    (left right buffer : ℕ) (hLeft : 0 < left) (hRight : 0 < right)
    (hLP : M ∣ left) (hRP : M ∣ right)
    (hStop : B.upper normal = B.lower normal + ((left + right : ℕ) : ℤ))
    (hFloorL : (buffer : ℤ) ≤ (left : ℤ)) (hFloorR : (buffer : ℤ) ≤ (right : ℤ))
    (L : LongRunExportAt P normal (projectedLatticeBox F.reserve normal)
      (projectedLatticeBox B normal) exit (B.lower normal) left a K)
    (R : LongRunExportAt P normal (projectedLatticeBox F.reserve normal)
      (projectedLatticeBox B normal) exit (B.lower normal + (left : ℤ)) right a K)
    (tangent : Fin 3) (guard : ℕ)
    (hWindows : ∀ p q, (L.port p).upper (normal.succAbove tangent) + (guard : ℤ) ≤
      (R.port q).lower (normal.succAbove tangent)) :
    ∃ Q : ScheduledRunPortPacket P A B movie normal M bottom top expansion a (2 * K) band,
      Q.toScheduledRunFootprint = F ∧
      ∃ e : Fin Q.count ≃ (Fin L.count ⊕ Fin R.count),
        (∀ p, Q.port p = Sum.elim L.port R.port (e p)) ∧
        (∀ p, (Q.port p).lower normal < (Q.port p).upper normal ∧
          (M : ℤ) ∣ (Q.port p).upper normal - (Q.port p).lower normal) ∧
        (∀ p, (Q.port p).upper movie = Q.reserve.upper movie) ∧
        (∀ p, (buffer : ℤ) ≤ (Q.port p).lower normal - A.lower normal ∨
          (buffer : ℤ) ≤ A.upper normal - (Q.port p).upper normal) ∧
        (∀ p,
          ((Q.port p).lower normal = B.lower normal ∨ (buffer : ℤ) ≤ (Q.port p).lower normal - B.lower normal) ∧
          ((Q.port p).upper normal = B.upper normal ∨ (buffer : ℤ) ≤ B.upper normal - (Q.port p).upper normal)) ∧
        ∀ p q, (Q.port (e.symm (Sum.inl p))).upper (normal.succAbove tangent) + (guard : ℤ) ≤
          (Q.port (e.symm (Sum.inr q))).lower (normal.succAbove tangent) := by sorry
