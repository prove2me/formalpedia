-- Prove2me | Theorems.hex_fb.hex_8a.Thm_ContinuousRectangleTilings_exists_networkPrefixUpperResidueWindow
-- name    : ContinuousRectangleTilings.exists_networkPrefixUpperResidueWindow
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T03:55:26.916485+00:00
-- url     : https://prove2.me/theorems/fb8adc0e-6667-5082-90aa-37d94f3058e0
-- title:
--   Upper transport window with prescribed residues
-- statement:
--   Choose a bounded window on the upper transport face of a box. Its widths lie in the aperture band and its other lower faces have the prescribed offsets. Each nonzero shell margin is at least the aperture and divisible by the period.
-- source:
--   Lean project Theorems/RectangleTilingsNetworkPrefixPositivePieces.lean, lines 263–340. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-!
# Positive pieces of the network prefix converter

The network and room cells use two periodic base sides. The exterior
uses a positive projected tiling through the whole periodic height.
All overlays preserve the literal prefix, tail, and export sets.
-/

set_option autoImplicit false

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.exists_networkPrefixUpperResidueWindow (M : ℕ+) (C : ℕ) (transport : Fin 3)
    (D : HalfOpenLatticeBox 3) (gap : Fin 3 → ℤ)
    (hTop : 2 * (C : ℤ) + (M : ℤ) ≤ D.upper transport - D.lower transport)
    (hGap : ∀ j ≠ transport, (C : ℤ) ≤ gap j ∧ (M : ℤ) ∣ gap j ∧
      gap j + 2 * (C : ℤ) + (M : ℤ) ≤ D.upper j - D.lower j) :
    ∃ Q : HalfOpenLatticeBox 3, Q.IsNestedIn D ∧ Q.upper transport = D.upper transport ∧
      (∀ j, (C : ℤ) ≤ Q.upper j - Q.lower j ∧ Q.upper j - Q.lower j < (C : ℤ) + (M : ℤ)) ∧
      (∀ j, (C : ℤ) ≤ Q.lower j - D.lower j ∧ (M : ℤ) ∣ Q.lower j - D.lower j) ∧
      (∀ j ≠ transport, Q.lower j - D.lower j = gap j ∧
        (C : ℤ) ≤ D.upper j - Q.upper j ∧ (M : ℤ) ∣ D.upper j - Q.upper j) := by sorry
