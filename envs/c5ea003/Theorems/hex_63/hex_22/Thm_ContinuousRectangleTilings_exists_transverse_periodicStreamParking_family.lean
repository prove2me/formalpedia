-- Prove2me | Theorems.hex_63.hex_22.Thm_ContinuousRectangleTilings_exists_transverse_periodicStreamParking_family
-- name    : ContinuousRectangleTilings.exists_transverse_periodicStreamParking_family
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T04:29:03.281857+00:00
-- url     : https://prove2.me/theorems/6322a253-c461-5153-8f17-9dadc4b8b40f
-- title:
--   Period-preserving transverse parking of a family of streams
-- statement:
--   Consider finitely many streams with bounded transverse widths and possibly different normal axes. Suppose every obstacle is bounded on the two axes transverse to some normal and the ambient box has the stated room. All streams admit phase-preserving transverse translations into the box with the prescribed margins, separated from all obstacles and from each other.
-- source:
--   Lean project Theorems/RectangleTilingsTransverseStreamParking.lean, lines 121–199.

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
import Definitions.hex_91.hex_80.Def_RectangleTilingsTransverseStreamParking
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Actual residue-correct parking lanes for long streams. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.exists_transverse_periodicStreamParking_family {ι κ : Type*}
    (ambient : HalfOpenLatticeBox 3) (M : ℕ+) (I : Finset ι)
    (source : ι → HalfOpenLatticeBox 3) (normal : ι → Fin 3)
    (J : Finset κ) (H : κ → HalfOpenLatticeBox 3) (bound width gap margin : ℕ)
    (hSource : ∀ p ∈ I, (source p).IsNestedIn ambient)
    (hWidth : ∀ p ∈ I, ∀ j ≠ normal p, (source p).upper j - (source p).lower j ≤ (width : ℤ))
    (hSmall : ∀ q ∈ J, ∃ n : Fin 3, ∀ j ≠ n, (H q).upper j - (H q).lower j ≤ (bound : ℤ))
    (hClear : ∀ j, ((((J.card + I.card + 1) * (width + (M : ℕ) + max bound width + 2 * gap) +
      2 * margin : ℕ)) : ℤ) ≤ ambient.upper j - ambient.lower j) :
    ∃ shift : ι → Site 3,
      let parked (p : ι) := (source p).translate (shift p)
      (∀ p ∈ I, shift p (normal p) = 0 ∧ (∀ j, (M : ℤ) ∣ shift p j) ∧
        (parked p).IsNestedIn ambient ∧
        (∀ j ≠ normal p, ambient.lower j + (margin : ℤ) ≤ (parked p).lower j ∧
          (parked p).upper j + (margin : ℤ) ≤ ambient.upper j) ∧
        (∀ q ∈ J, (parked p).SeparatedBy (H q) (gap : ℤ))) ∧
      (I : Set ι).Pairwise fun p q => (parked p).SeparatedBy (parked q) (gap : ℤ) := by sorry
