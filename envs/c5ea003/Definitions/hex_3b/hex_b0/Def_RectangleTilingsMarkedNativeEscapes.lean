-- Prove2me | Definitions.hex_3b.hex_b0.Def_RectangleTilingsMarkedNativeEscapes
-- name    : RectangleTilingsMarkedNativeEscapes
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:58:16.509786+00:00
-- url     : https://prove2.me/theorems/3bb031e8-accc-53b4-ba27-65c2184146c2
-- title:
--   RectangleTilingsMarkedNativeEscapes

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
import Definitions.hex_de.hex_c3.Def_RectangleTilingsRodTerminalEscapes
import Definitions.hex_9f.hex_b5.Def_RectangleTilingsRodPrivateColumns
import Definitions.hex_b9.hex_67.Def_RectangleTilingsTerminalEscapes
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_70.hex_6a.Def_RectangleTilingsPrivateColumnPlacement
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Native exits with a marked own target

All target and foreign rods constrain the private columns. A native room
and its local exit may meet the room's own marked target; every other
target and every foreign carrier remains protected.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings.RodTerminalEscapes

open SparseDetours PrivateColumnPlacement TerminalEscapes

structure MarkedEscapeSpec {κ ι : Type} (I : Finset κ) (J : Finset ι)
    (T : κ → HalfOpenLatticeBox 2) (R : ι → HalfOpenLatticeBox 3) (normal : ι → Fin 3)
    (own : κ → ι) (start : κ → ℤ) (height : κ → ℕ) (B : HalfOpenLatticeBox 2)
    (N K M width a gap margin : ℕ) (q : κ → Site 2) (level : κ → ℤ) : Prop where
  escape : EscapeSpec I T B q level N M a gap
  columns : ∀ t ∈ I, ∀ j, B.lower j + (margin : ℤ) ≤ q t j ∧
    q t j + (a : ℤ) + margin ≤ B.upper j ∧
    |q t j - (T t).lower j| ≤ (lookupWidth N (N + K) M width a gap : ℤ) + margin ∧
    Int.ModEq (M : ℤ) (q t j) ((T t).lower j)
  terminalClear : ∀ t ∈ I, ∀ s ∈ I, ∀ j, corridorClear a gap (T s) j (q t j)
  columnPair : ∀ s ∈ I, ∀ t ∈ I, s ≠ t → ∀ j,
    q s j + (a : ℤ) + gap ≤ q t j ∨ q t j + (a : ℤ) + gap ≤ q s j
  shortClear : ∀ t ∈ I, ∀ r ∈ J, ∀ j : Fin 2, normal r ≠ j.succ →
    corridorClear a gap (RodPrivateColumns.transverse (R r)) j (q t j)
  columnRod : ∀ t ∈ I, ∀ r ∈ J, ∀ z H,
    (tailPrismBox z H (square a (q t))).SeparatedBy (R r) gap
  localProtected : ∀ t ∈ I, ∀ r ∈ J, r ≠ own t → ∀ k,
    (tailPrismBox (start t) (height t) (piece a (T t) (q t) (level t) k)).SeparatedBy (R r) gap
  localPair : ∀ s ∈ I, ∀ t ∈ I, s ≠ t → ∀ k l,
    (tailPrismBox (start s) (height s) (piece a (T s) (q s) (level s) k)).SeparatedBy
      (tailPrismBox (start t) (height t) (piece a (T t) (q t) (level t) l)) gap
  localBound : ∀ t ∈ I, ∀ k j,
    (tailPrismBox (start t) (height t) (T t)).lower j - radius N K M width a gap margin ≤
      (tailPrismBox (start t) (height t) (piece a (T t) (q t) (level t) k)).lower j ∧
    (tailPrismBox (start t) (height t) (piece a (T t) (q t) (level t) k)).upper j ≤
      (tailPrismBox (start t) (height t) (T t)).upper j + radius N K M width a gap margin



end ContinuousRectangleTilings.RodTerminalEscapes


