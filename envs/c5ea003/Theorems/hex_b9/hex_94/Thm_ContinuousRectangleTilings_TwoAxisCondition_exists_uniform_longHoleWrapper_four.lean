-- Prove2me | Theorems.hex_b9.hex_94.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_uniform_longHoleWrapper_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_longHoleWrapper_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T08:14:32.133476+00:00
-- url     : https://prove2.me/theorems/b994820e-bce0-54dc-a5af-6da2d60af0db
-- title:
--   Uniform positive wrapper of a long physical hole
-- statement:
--   Wrap a positive periodic extrusion of a physical hole with boundedly many ports at a chosen projected exit face. The ports stretch for exactly the original long coordinate and have the prescribed lower widths in the other coordinates. The width and clearance thresholds are chosen before the projected hole lengths.
-- source:
--   Lean project Theorems/RectangleTilingsUniformLongHoleWrapper.lean, lines 35–175. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

import Mathlib.Data.Fintype.EquivFin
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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_5b.hex_05.Def_RectangleTilingsFaceFragmentBoxes
import Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_ef.hex_13.Def_RectangleTilingsBoundedPhysicalHoleFiller
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Long-hole wrappers with clearance independent of the physical side bound. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_longHoleWrapper_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (i : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum a K room gap : ℕ, 0 < minimum ∧ minimum ≤ a ∧
      ∀ (B physical : HalfOpenLatticeBox 3) (periodAxis exitAxis : Fin 3),
      physical.IsNestedIn B →
      (∀ j, (minimum : ℤ) ≤ physical.upper j - physical.lower j) →
      (∀ j, (room : ℤ) ≤ (physical.lower j - B.lower j) + (B.upper j - physical.upper j)) →
      ((M : ℕ) : ℤ) ∣ B.upper periodAxis - B.lower periodAxis →
      (∀ j, (physical.lower j = B.lower j ∨ (gap : ℤ) ≤ physical.lower j - B.lower j) ∧
        (physical.upper j = B.upper j ∨ (gap : ℤ) ≤ B.upper j - physical.upper j)) →
      physical.upper exitAxis + ((a * (M : ℕ) + gap : ℕ) : ℤ) ≤ B.upper exitAxis →
      ∀ (start : ℤ) (length : ℕ), 0 < length → (M : ℕ) ∣ length →
      ∃ (r : ℕ) (ports : Fin r → HalfOpenLatticeBox 4),
        let hole := extrudedRegion i start length physical.finsetCells
        let full := extrudedRegion i start length B.finsetCells
        let reserved := (Finset.univ : Finset (Fin r)).biUnion (fun p => (ports p).finsetCells)
        r ≤ K ∧
        (∀ p, (ports p).lower i = start ∧ (ports p).upper i = start + (length : ℤ) ∧
          (ports p).upper (i.succAbove exitAxis) = B.upper exitAxis ∧
          ∀ j ≠ i, (a : ℤ) ≤ (ports p).upper j - (ports p).lower j) ∧
        Pairwise (fun p q => Disjoint (ports p).finsetCells (ports q).finsetCells) ∧
        Disjoint hole reserved ∧ hole ∪ reserved ⊆ full ∧
        FiniteRegionTiling P (full \ (hole ∪ reserved)) := by sorry
