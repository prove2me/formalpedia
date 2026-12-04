-- Prove2me | Theorems.hex_37.hex_d5.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_bounded_guardedCompactInverse
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_bounded_guardedCompactInverse
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T04:24:17.056752+00:00
-- url     : https://prove2.me/theorems/37d56b8f-7285-5620-a8f0-bf688e8a3b61
-- title:
--   A bounded positive inverse for a compact carrier missing a cut
-- statement:
--   A sufficiently deep four-dimensional carrier that misses a designated coordinate cut and is divisible side by side by one palette box admits a guarded enlargement by a bounded number of disjoint palette-divisible boxes. They cover its exact shell, meet the prescribed width and endpoint bounds, and their charges sum to the inverse of the original carrier in all sixteen orthants.
-- source:
--   Lean project Theorems/RectangleTilingsCompactPacketReduction.lean, lines 699–851. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, face fragments and periodic cancellation (lines 169–192).

import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Data.Fintype.EquivFin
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
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Definitions.hex_eb.hex_fc.Def_RectangleTilingsCompactPacketReduction
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Exact compact-packet reduction

A compact carrier may be enlarged on a missed cut's own side. The
guard keeps exact orthant charges, including at literal boundary contact.
-/

set_option autoImplicit false
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped BigOperators











namespace ContinuousRectangleTilings.HalfOpenLatticeBox











end ContinuousRectangleTilings.HalfOpenLatticeBox

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_bounded_guardedCompactInverse {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) (j : Fin 4)
    (a : ℤ) (ha : 0 < a) (haM : Int.ModEq (M : ℤ) a 1) :
    ∃ (depth : ℤ) (bound : ℕ) (collar : ℤ), a ≤ depth ∧ 0 < collar ∧
      ∀ (C : HalfOpenLatticeBox 4) (R : ↥P), ¬ C.CrossesZero j →
      (∀ i, depth ≤ C.upper i - C.lower i ∧
        (C.CrossesZero i → depth ≤ -C.lower i ∧ depth ≤ C.upper i) ∧
        (C.lower i ≠ 0 → a ≤ |C.lower i|) ∧ (C.upper i ≠ 0 → a ≤ |C.upper i|)) →
      (∀ i, (R.val i : ℤ) ∣ C.upper i - C.lower i) →
      ∃ (W : HalfOpenLatticeBox 4) (T : Finset (AnchoredBox P)) (B : AnchoredBox P → HalfOpenLatticeBox 4),
        C.IsNestedIn W ∧ C.GuardsMissedCuts W ∧ W.lower j = C.lower j ∧ W.upper j = C.upper j ∧
        (∀ i, C.lower i - W.lower i < collar ∧ W.upper i - C.upper i < collar) ∧
        T.card ≤ bound ∧ (T : Set (AnchoredBox P)).PairwiseDisjoint (fun D => (B D).finsetCells) ∧
        T.biUnion (fun D => (B D).finsetCells) = W.finsetCells \ C.finsetCells ∧
        (∀ D ∈ T, (B D).IsNestedIn W ∧ ¬ (B D).CrossesZero j ∧
          ∀ i, a ≤ (B D).upper i - (B D).lower i ∧
            ((D.tile.val i : ℤ) ∣ (B D).upper i - (B D).lower i) ∧
            ((B D).lower i ≠ 0 → a ≤ |(B D).lower i|) ∧
            ((B D).upper i ≠ 0 → a ≤ |(B D).upper i|)) ∧
        ∀ σ, (∑ D ∈ T, orthantFragmentCharge P (B D).finsetCells σ) =
          -orthantFragmentCharge P C.finsetCells σ := by sorry
