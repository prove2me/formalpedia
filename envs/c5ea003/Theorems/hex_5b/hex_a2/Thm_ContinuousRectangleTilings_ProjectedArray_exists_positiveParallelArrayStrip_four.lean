-- Prove2me | Theorems.hex_5b.hex_a2.Thm_ContinuousRectangleTilings_ProjectedArray_exists_positiveParallelArrayStrip_four
-- name    : ContinuousRectangleTilings.ProjectedArray.exists_positiveParallelArrayStrip_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T11:57:32.597485+00:00
-- url     : https://prove2.me/theorems/5ba2a279-5c54-5527-81a0-47607878f2fb
-- title:
--   Positive parallel strips for waiting and birth arrays
-- statement:
--   For a separated indexed array family in one periodic strip, construct a positive array stage according to its waiting or prescribed-height mode. Waiting preserves the literal carriers, while a birth begins at the empty boundary and installs the prescribed carriers. A positive-height neutral birth may emit a bounded family of grouped top ports.
-- source:
--   Lean project Theorems/RectangleTilingsPositiveParallelArrayStrip.lean, lines 15–105. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, What has to be balanced (lines 141–167), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Definitions.hex_8f.hex_79.Def_RectangleTilingsWaitingArrayRooms
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_85.hex_cb.Def_RectangleTilingsGroupedArrayConverters
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Compile the waiting and neutral birth strips with one set of constants. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

section
namespace ContinuousRectangleTilings.ProjectedArray
end ContinuousRectangleTilings.ProjectedArray
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}

theorem ContinuousRectangleTilings.ProjectedArray.exists_positiveParallelArrayStrip_four
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ pad upper minScale : ℕ, 0 < pad ∧ 0 < upper ∧ 0 < minScale ∧
    ∀ scale : ℕ, minScale ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ maxCount : ℕ, ∃ gap room bound : ℕ,
    ∀ {ι : Type} (I : Finset ι) (a : ι → Atom P) (B : HalfOpenLatticeBox 3)
      (mode : Option ℕ) (start : ℤ) (H : ℕ),
      I.card ≤ maxCount →
      (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
      (∀ j, (M : ℤ) ∣ B.upper j - B.lower j) →
      (M : ℕ) ∣ H →
      (∀ p ∈ I, mode.getD (a p).height ≤ H) →
      (∀ p ∈ I, ∀ j, B.lower j + (gap : ℤ) ≤ (arrayFootprint movie (a p) scale).lower j ∧
        (arrayFootprint movie (a p) scale).upper j + (gap : ℤ) ≤ B.upper j) →
      ((I : Set ι).Pairwise fun p q => (arrayFootprint movie (a p) scale).SeparatedBy
        (arrayFootprint movie (a q) scale) (gap : ℤ)) →
      (∀ k, mode = some k → 0 < k → pad ≤ k ∧ k + pad ≤ H ∧
        (∑ p ∈ I, footprintCharge M movie (a p)) = 0) →
      let key := fun p => ((a p).tile, (a p).anchor)
      Set.InjOn key (I : Set ι) →
      ∃ A B' : ArrayBoundary P movie scale, ∃ ports : Finset (Site 4),
        A.carriers = (if mode.isSome then ∅ else I.image key) ∧
        B'.carriers = I.image key ∧
        (∀ p ∈ I, mode = none → A.height (key p) = (a p).height) ∧
        (∀ p ∈ I, B'.height (key p) = mode.getD (a p).height) ∧
        PositiveArrayStage B.finsetCells A B' ports start H ∧
        (ports = ∅ ∨ ∃ k : ℕ, mode = some k ∧ 0 < k ∧
          ∃ R : GroupedArrayTopExports P M movie upper bound (start + (k : ℤ)) (start + (H : ℤ))
            (B.finsetCells \ arrayRowBase movie scale (fun j => a (I.equivFin.symm j).val)), ports = R.region) := by sorry
