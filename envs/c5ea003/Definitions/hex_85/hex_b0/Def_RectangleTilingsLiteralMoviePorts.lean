-- Prove2me | Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
-- name    : RectangleTilingsLiteralMoviePorts
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:37:27.939484+00:00
-- url     : https://prove2.me/theorems/85b05585-b3e5-5f57-8f78-ed438e33f392
-- title:
--   RectangleTilingsLiteralMoviePorts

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
import Definitions.hex_62.hex_22.Def_RectangleTilingsSelectedArrayUpdates
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_df.hex_99.Def_RectangleTilingsBoundaryReflection
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Literal oriented intervals for the outgoing array streams. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

/-- Finite rectangular outlets through one movie face. Each carries
its own non-movie periodic normal interval. -/
structure LiteralMoviePorts (M : ℕ+) (movie : Fin 4) (face : ℤ) (upper bound : ℕ)
    (forward : Bool) (cells : Finset (Site 4)) where
  count : ℕ
  count_le : count ≤ bound
  box : Fin count → HalfOpenLatticeBox 4
  normal : Fin count → Fin 4
  normal_ne : ∀ j, normal j ≠ movie
  normal_pos : ∀ j, (box j).lower (normal j) < (box j).upper (normal j)
  periodic : ∀ j, (M : ℤ) ∣ (box j).upper (normal j) - (box j).lower (normal j)
  transverse : ∀ j k, k ≠ normal j → 0 < (box j).upper k - (box j).lower k ∧
    (box j).upper k - (box j).lower k ≤ (upper : ℤ)
  on_face : ∀ j, (if forward then (box j).upper movie else (box j).lower movie) = face
  disjoint : Pairwise (fun j k => Disjoint (box j).finsetCells (box k).finsetCells)
  cover : (Finset.univ : Finset (Fin count)).biUnion (fun j => (box j).finsetCells) = cells

namespace LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {cut top : ℤ} {upper bound : ℕ} {base : Finset (Site 3)}



def empty (M : ℕ+) (movie : Fin 4) (face : ℤ) (upper bound : ℕ) (forward : Bool) :
    LiteralMoviePorts M movie face upper bound forward ∅ where
  count := 0
  count_le := Nat.zero_le _
  box := Fin.elim0
  normal := Fin.elim0
  normal_ne := fun j => Fin.elim0 j
  normal_pos := fun j => Fin.elim0 j
  periodic := fun j => Fin.elim0 j
  transverse := fun j => Fin.elim0 j
  on_face := fun j => Fin.elim0 j
  disjoint := fun j => Fin.elim0 j
  cover := by simp

def reflect {U : Finset (Site 4)} (S : LiteralMoviePorts M movie top upper bound true U) (c : ℤ) :
    LiteralMoviePorts M movie (c - top) upper bound false (reflectRegion movie c U) where
  count := S.count
  count_le := S.count_le
  box := fun j => (S.box j).reflect movie c
  normal := S.normal
  normal_ne := S.normal_ne
  normal_pos := by
    intro j
    simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne (S.normal_ne j)] using S.normal_pos j
  periodic := by
    intro j
    simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne (S.normal_ne j)] using S.periodic j
  transverse := by
    intro j k hk
    by_cases h : k = movie
    · subst k
      have hWidth := S.transverse j movie hk
      simp only [HalfOpenLatticeBox.reflect, Function.update_self]
      constructor <;> omega
    · simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne h] using S.transverse j k hk
  on_face := by
    intro j
    have h : (S.box j).upper movie = top := S.on_face j
    simp [HalfOpenLatticeBox.reflect, h]
  disjoint := by
    intro j k h
    rw [← reflectRegion_box, ← reflectRegion_box]
    exact reflectRegion_disjoint movie c (S.disjoint h)
  cover := by
    calc
      _ = Finset.univ.biUnion (fun j => reflectRegion movie c (S.box j).finsetCells) :=
        Finset.biUnion_congr rfl (fun j _ => (reflectRegion_box (S.box j) movie c).symm)
      _ = reflectRegion movie c (Finset.univ.biUnion fun j => (S.box j).finsetCells) :=
        (reflectRegion_biUnion movie c _ _).symm
      _ = _ := congrArg (reflectRegion movie c) S.cover

end LiteralMoviePorts
end ContinuousRectangleTilings.ProjectedArray


