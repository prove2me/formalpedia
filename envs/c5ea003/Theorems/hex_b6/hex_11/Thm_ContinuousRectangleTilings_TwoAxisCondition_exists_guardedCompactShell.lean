-- Prove2me | Theorems.hex_b6.hex_11.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_guardedCompactShell
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_guardedCompactShell
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T04:22:50.852492+00:00
-- url     : https://prove2.me/theorems/b611d805-2ba0-50b5-b236-f9a180d9a606
-- title:
--   A positive compact shell preserving missed coordinate cuts
-- statement:
--   Suppose a four-dimensional carrier is divisible side by side by one palette box and misses the zero cut along a designated, sufficiently wide axis. The theorem positively enlarges the carrier with bounded endpoint growth. It keeps that axis unchanged, preserves every missed cut, and makes each orthant fragment of the enlarged box have zero charge.
-- source:
--   Lean project Theorems/RectangleTilingsCompactPacketReduction.lean, lines 196–388. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, face fragments and periodic cancellation (lines 169–192).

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
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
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

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_guardedCompactShell {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) (j : Fin 4) :
    ∃ cutoff : ℕ, ∀ (C : HalfOpenLatticeBox 4) (R : ↥P),
      (∀ i, C.lower i ≤ C.upper i) → (cutoff : ℤ) ≤ C.upper j - C.lower j →
      ¬ C.CrossesZero j → (∀ i, (R.val i : ℤ) ∣ C.upper i - C.lower i) →
      ∃ W : HalfOpenLatticeBox 4, C.IsNestedIn W ∧ C.GuardsMissedCuts W ∧
        W.lower j = C.lower j ∧ W.upper j = C.upper j ∧
        (∀ i, C.lower i - W.lower i < (cutoff : ℤ) + 2 * (M : ℤ) ∧
          W.upper i - C.upper i < (cutoff : ℤ) + 2 * (M : ℤ)) ∧
        (∀ i ≠ j, if C.CrossesZero i then
          (M : ℤ) ∣ W.lower i ∧ (M : ℤ) ∣ W.upper i else (M : ℤ) ∣ W.upper i - W.lower i) ∧
        FiniteRegionTiling P (W.finsetCells \ C.finsetCells) ∧
        (∀ σ, orthantFragmentCharge P W.finsetCells σ = 0) := by sorry
