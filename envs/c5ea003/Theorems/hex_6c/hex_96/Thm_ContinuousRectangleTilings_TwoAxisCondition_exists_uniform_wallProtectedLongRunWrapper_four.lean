-- Prove2me | Theorems.hex_6c.hex_96.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_uniform_wallProtectedLongRunWrapper_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_wallProtectedLongRunWrapper_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T08:23:24.114883+00:00
-- url     : https://prove2.me/theorems/6c966a5f-f51d-5408-b66c-cd674d187c52
-- title:
--   A wall-protected positive wrapper for a long run
-- statement:
--   For admissible nested physical-run geometry and a positive period-multiple slab length, the theorem builds a uniformly bounded family of long-run outlets and tiles the region outside both the physical run and the outlets. The ports end at the prescribed exit face and remain separated from the transverse walls of the larger ambient box.
-- source:
--   Lean project Theorems/RectangleTilingsWallProtectedLongRunWrapper.lean, lines 12–161. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and long-hole endpoint geometry (lines 194–204).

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_5b.hex_05.Def_RectangleTilingsFaceFragmentBoxes
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_ef.hex_13.Def_RectangleTilingsBoundedPhysicalHoleFiller
import Definitions.hex_67.hex_58.Def_RectangleTilingsContractionFreeRunFrames
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Select the complete direct long-run wrapper with a quantitative wall margin. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_wallProtectedLongRunWrapper_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (i : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∀ floor : ℕ, ∃ minimum a K : ℕ, 0 < minimum ∧ floor ≤ minimum ∧ minimum ≤ a ∧
      ∀ gapFloor : ℕ, ∃ room gap : ℕ, gapFloor ≤ gap ∧
      ∀ (A B physical : HalfOpenLatticeBox 3) (periodAxis exitAxis : Fin 3),
      B.IsNestedIn A → physical.IsNestedIn B →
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
        (∀ p j, (ports p).upper (i.succAbove j) - (ports p).lower (i.succAbove j) ≤
          2 * ((a * (M : ℕ) : ℕ) : ℤ)) ∧
        (∀ p j, j ≠ exitAxis →
          ((a * (M : ℕ) + 2 * gap : ℕ) : ℤ) ≤ (ports p).lower (i.succAbove j) - A.lower j ∧
          ((a * (M : ℕ) + 2 * gap : ℕ) : ℤ) ≤ A.upper j - (ports p).upper (i.succAbove j)) ∧
        (Pairwise fun p q => (ports p).SeparatedBy (ports q) (gapFloor : ℤ)) ∧
        (∀ p q j, j ≠ exitAxis →
          (ports p).upper (i.succAbove j) - (ports q).lower (i.succAbove j) ≤ (room : ℤ)) ∧
        Pairwise (fun p q => Disjoint (ports p).finsetCells (ports q).finsetCells) ∧
        Disjoint hole reserved ∧ hole ∪ reserved ⊆ full ∧
        FiniteRegionTiling P (full \ (hole ∪ reserved)) := by sorry
