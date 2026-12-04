-- Prove2me | Theorems.hex_d2.hex_6a.Thm_ContinuousRectangleTilings_exists_strictWholePhaseFinger_normalEnclosure
-- name    : ContinuousRectangleTilings.exists_strictWholePhaseFinger_normalEnclosure
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T10:41:06.716484+00:00
-- url     : https://prove2.me/theorems/d26aaa4a-efba-5112-9159-776086b96007
-- title:
--   Strict phase-compatible normal enclosures for whole fingers
-- statement:
--   Enlarge a physical box in one normal coordinate within the ambient box so that its clipped finger has the chosen period phase and at least the prescribed width. An endpoint touches an ambient wall exactly when the original box does. Otherwise the new endpoint lies strictly inside the phase window with the required padding and bounded growth.
-- source:
--   Lean project Theorems/RectangleTilingsStrictWholeFingerRooms.lean, lines 11–173. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

import Mathlib.Tactic.FinCases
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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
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
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

/-! Actual noncontact native rooms avoid both cap boundary slices strictly. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.exists_strictWholePhaseFinger_normalEnclosure {d : ℕ} (A B : HalfOpenLatticeBox d)
    (axis : Fin d) (M : ℕ+) (pad room capDepth : ℕ) (lo hi phase : ℤ)
    (hLo : A.lower axis ≤ lo) (hHi : hi ≤ A.upper axis)
    (hLoPhase : lo ≡ phase [ZMOD (M : ℤ)]) (hHiPhase : hi ≡ phase [ZMOD (M : ℤ)])
    (hCapLo : lo - A.lower axis ≤ (capDepth : ℤ))
    (hCapHi : A.upper axis - hi ≤ (capDepth : ℤ))
    (hSpan : 2 * ((room + pad + (M : ℕ) : ℕ) : ℤ) ≤ hi - lo)
    (hPad : room ≤ pad) (hInside : B.IsNestedIn A)
    (hFreeLo : B.lower axis = A.lower axis ∨
      ((capDepth + room + pad + (M : ℕ) : ℕ) : ℤ) ≤ B.lower axis - A.lower axis)
    (hFreeHi : B.upper axis = A.upper axis ∨
      ((capDepth + room + pad + (M : ℕ) : ℕ) : ℤ) ≤ A.upper axis - B.upper axis) :
    ∃ a b : ℤ,
      let E := B.axisSlab axis a b
      B.IsNestedIn E ∧ E.IsNestedIn A ∧
      (a = A.lower axis ↔ B.lower axis = A.lower axis) ∧
      (b = A.upper axis ↔ B.upper axis = A.upper axis) ∧
      ((B.lower axis = a ∧ a = A.lower axis) ∨ (pad : ℤ) ≤ B.lower axis - a) ∧
      ((B.upper axis = b ∧ b = A.upper axis) ∨ (pad : ℤ) ≤ b - B.upper axis) ∧
      B.lower axis - a < ((capDepth + room + pad + (M : ℕ) : ℕ) : ℤ) ∧
      b - B.upper axis < ((capDepth + room + pad + (M : ℕ) : ℕ) : ℤ) ∧
      max lo a ≡ phase [ZMOD (M : ℤ)] ∧ min hi b ≡ phase [ZMOD (M : ℤ)] ∧
      (room : ℤ) ≤ min hi b - max lo a ∧
      (a < lo ↔ B.lower axis = A.lower axis ∧ A.lower axis < lo) ∧
      (hi < b ↔ B.upper axis = A.upper axis ∧ hi < A.upper axis) ∧
      (B.lower axis ≠ A.lower axis → lo < a) ∧ (B.upper axis ≠ A.upper axis → b < hi) := by sorry
