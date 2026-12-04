-- Prove2me | Theorems.hex_83.hex_b9.Thm_ContinuousRectangleTilings_exists_transverse_periodicStreamParking
-- name    : ContinuousRectangleTilings.exists_transverse_periodicStreamParking
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T04:27:48.154486+00:00
-- url     : https://prove2.me/theorems/83b9569c-a876-5c42-a446-f9e1c98ec524
-- title:
--   Period-preserving transverse parking of one stream
-- statement:
--   Let a three-dimensional stream fit its ambient box, with bounded transverse widths. Each obstacle has at least one bounded transverse side. Given the stated room budget, there is a translation divisible by $M$ in every coordinate and zero on the normal axis which parks the stream inside the ambient box, with the requested transverse margin and separation from every obstacle.
-- source:
--   Lean project Theorems/RectangleTilingsTransverseStreamParking.lean, lines 15–119.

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

theorem ContinuousRectangleTilings.exists_transverse_periodicStreamParking {ι : Type*}
    (ambient source : HalfOpenLatticeBox 3) (normal : Fin 3) (M : ℕ+)
    (I : Finset ι) (H : ι → HalfOpenLatticeBox 3) (bound width gap margin : ℕ)
    (hSource : source.IsNestedIn ambient)
    (hWidth : ∀ j ≠ normal, source.upper j - source.lower j ≤ (width : ℤ))
    (hSmall : ∀ p ∈ I, ∃ j ≠ normal, (H p).upper j - (H p).lower j ≤ (bound : ℤ))
    (hClear : ∀ j ≠ normal, ((((I.card + 1) * (width + (M : ℕ) + bound + 2 * gap) + 2 * margin : ℕ)) : ℤ) ≤
      ambient.upper j - ambient.lower j) :
    ∃ shift : Site 3,
      let parked := source.translate shift
      shift normal = 0 ∧ (∀ j, (M : ℤ) ∣ shift j) ∧
      parked.IsNestedIn ambient ∧
      (∀ j ≠ normal, ambient.lower j + (margin : ℤ) ≤ parked.lower j ∧
        parked.upper j + (margin : ℤ) ≤ ambient.upper j) ∧
      (∀ p ∈ I, parked.SeparatedBy (H p) (gap : ℤ)) := by sorry
