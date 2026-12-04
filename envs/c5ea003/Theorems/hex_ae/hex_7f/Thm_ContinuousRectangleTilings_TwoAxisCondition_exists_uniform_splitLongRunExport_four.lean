-- Prove2me | Theorems.hex_ae.hex_7f.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_uniform_splitLongRunExport_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_splitLongRunExport_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T08:24:17.986401+00:00
-- url     : https://prove2.me/theorems/ae7f337a-687f-56d5-9e4b-ed59805d6247
-- title:
--   Two separated exports from successive slabs of a long run
-- statement:
--   Given an admissible projected long-hole region and two consecutive movie slabs of period-multiple heights, the theorem builds a positive run export in each slab. Outlets are uniformly bounded and separated within each slab. A specified tangential guard separates every outlet of the first slab from every outlet of the second.
-- source:
--   Lean project Theorems/RectangleTilingsSplitLongRunExport.lean, lines 32–219. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and long-hole endpoint geometry (lines 194–204).

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_03.hex_06.Def_RectangleTilingsSplitLongRunExport
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The two halves of one full-span run export through disjoint
transverse windows, even when the physical cross-section is large. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_splitLongRunExport_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (i : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    threshold ≤ (M : ℕ) → ∀ floor : ℕ,
    ∃ minimum a K : ℕ, 0 < minimum ∧ floor ≤ minimum ∧ minimum ≤ a ∧
    ∀ gapFloor : ℕ, ∃ room depth laneWidth gap : ℕ,
    ∀ (B physical : HalfOpenLatticeBox 3) (period exit tangent : Fin 3), tangent ≠ exit →
      physical.IsNestedIn B →
      (∀ j, (minimum : ℤ) ≤ physical.upper j - physical.lower j) →
      (∀ j, (room : ℤ) ≤ (physical.lower j - B.lower j) + (B.upper j - physical.upper j)) →
      ((M : ℕ) : ℤ) ∣ B.upper period - B.lower period →
      (∀ j, (physical.lower j = B.lower j ∨ (gap : ℤ) ≤ physical.lower j - B.lower j) ∧
        (physical.upper j = B.upper j ∨ (gap : ℤ) ≤ B.upper j - physical.upper j)) →
      physical.upper exit + (depth : ℤ) ≤ B.upper exit →
      ∀ (guard : ℕ),
      ((2 * (2 * laneWidth + guard + 2 * depth) : ℕ) : ℤ) ≤
        (physical.lower tangent - B.lower tangent) + (B.upper tangent - physical.upper tangent) →
      ∀ (start : ℤ) (left right : ℕ), (M : ℕ) ∣ left → (M : ℕ) ∣ right →
      ∃ (L : LongRunExportAt P i B physical exit start left a K)
        (R : LongRunExportAt P i B physical exit (start + (left : ℤ)) right a K),
        (∀ p j, (L.port p).upper (i.succAbove j) - (L.port p).lower (i.succAbove j) ≤
          2 * ((a * (M : ℕ) : ℕ) : ℤ)) ∧
        (∀ p j, (R.port p).upper (i.succAbove j) - (R.port p).lower (i.succAbove j) ≤
          2 * ((a * (M : ℕ) : ℕ) : ℤ)) ∧
        (∀ p j, j ≠ exit → (gapFloor : ℤ) ≤ (L.port p).lower (i.succAbove j) - B.lower j ∧
          (gapFloor : ℤ) ≤ B.upper j - (L.port p).upper (i.succAbove j)) ∧
        (∀ p j, j ≠ exit → (gapFloor : ℤ) ≤ (R.port p).lower (i.succAbove j) - B.lower j ∧
          (gapFloor : ℤ) ≤ B.upper j - (R.port p).upper (i.succAbove j)) ∧
        (Pairwise fun p q => (L.port p).SeparatedBy (L.port q) (gapFloor : ℤ)) ∧
        (Pairwise fun p q => (R.port p).SeparatedBy (R.port q) (gapFloor : ℤ)) ∧
        (∀ p q j, j ≠ exit →
          (L.port p).upper (i.succAbove j) - (L.port q).lower (i.succAbove j) ≤ (room : ℤ)) ∧
        (∀ p q j, j ≠ exit →
          (R.port p).upper (i.succAbove j) - (R.port q).lower (i.succAbove j) ≤ (room : ℤ)) ∧
        ∀ l r, (L.port l).upper (i.succAbove tangent) + (guard : ℤ) ≤
          (R.port r).lower (i.succAbove tangent) := by sorry
