-- Prove2me | Theorems.hex_74.hex_55.Thm_ContinuousRectangleTilings_ProjectedArray_exists_arrayGridPlacement
-- name    : ContinuousRectangleTilings.ProjectedArray.exists_arrayGridPlacement
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T08:07:33.801641+00:00
-- url     : https://prove2.me/theorems/745530c1-365e-59fb-8785-f4de5a7e776f
-- title:
--   One array placement for birth and death strips
-- statement:
--   Place each atom with its original tile, height and anchor residues so that it simultaneously lies inside its assigned birth and death strips. The placed footprints satisfy the prescribed margins and pairwise separation.
-- source:
--   Lean project Theorems/RectangleTilingsArrayGridPlacement.lean, lines 53–131. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192).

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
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
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Finset.Sort
import Definitions.hex_e8.hex_a0.Def_RectangleTilingsArrayGridPlacement
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! A fixed grid groups the same physical arrays by birth rows and death columns. -/

set_option autoImplicit false
set_option maxHeartbeats 2250000
noncomputable section

section
namespace ContinuousRectangleTilings.ProjectedArray
end ContinuousRectangleTilings.ProjectedArray
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

theorem ContinuousRectangleTilings.ProjectedArray.exists_arrayGridPlacement (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (n scale g rows cols width : ℕ) (ha : Nat.ModEq (M : ℕ) scale 1)
    (B : HalfOpenLatticeBox 3) (atoms : Fin n → Atom P)
    (row : Fin n → Fin rows) (col : Fin n → Fin cols)
    (hWide : footprintPackingWidth (M : ℕ) scale g n ≤ width)
    (hDepth : (footprintPackingWidth (M : ℕ) scale g n : ℤ) ≤ B.upper 2 - B.lower 2)
    (hRows : (rows : ℤ) * (width : ℤ) ≤ B.upper 0 - B.lower 0)
    (hCols : (cols : ℤ) * (width : ℤ) ≤ B.upper 1 - B.lower 1) :
    ∃ placed : Fin n → Atom P,
      (∀ j, (placed j).tile = (atoms j).tile ∧ (placed j).height = (atoms j).height ∧
        ∀ k, Int.ModEq ((M : ℕ) : ℤ) ((placed j).anchor k) ((atoms j).anchor k)) ∧
      (∀ j k (G : HalfOpenLatticeBox 3),
        (G = arrayGridStrip B 0 width (row j).val ∨ G = arrayGridStrip B 1 width (col j).val) →
        G.lower k + (g : ℤ) ≤ (arrayFootprint i (placed j) scale).lower k ∧
        (arrayFootprint i (placed j) scale).upper k + (g : ℤ) ≤ G.upper k) ∧
      Pairwise (fun j k => (arrayFootprint i (placed j) scale).SeparatedBy
        (arrayFootprint i (placed k) scale) (g : ℤ)) := by sorry
