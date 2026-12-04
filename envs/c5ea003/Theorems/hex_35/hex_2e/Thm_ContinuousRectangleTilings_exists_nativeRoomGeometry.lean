-- Prove2me | Theorems.hex_35.hex_2e.Thm_ContinuousRectangleTilings_exists_nativeRoomGeometry
-- name    : ContinuousRectangleTilings.exists_nativeRoomGeometry
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T08:07:08.366835+00:00
-- url     : https://prove2.me/theorems/352ed1de-a33a-5e3b-8ea8-b37af573ac57
-- title:
--   Bounded native rooms around a finite port family
-- statement:
--   For a finite family of bounded positive ports nested in the ambient box with the required clearance or literal contact at each face, the theorem chooses native rooms containing the original ports with the specified padding, width and contact geometry.
-- source:
--   Lean project Theorems/RectangleTilingsNativeRoomSelection.lean, lines 28–89. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and local geometry (lines 194–204).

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
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Actual clipped native rooms selected around bounded physical ports. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.exists_nativeRoomGeometry {κ : Type} [Fintype κ] (C bound : ℕ) (hC : 0 < C)
    (ambient : HalfOpenLatticeBox 3) (port : κ → HalfOpenLatticeBox 3)
    (hAmbient : ∀ j, ((bound + C : ℕ) : ℤ) ≤ ambient.upper j - ambient.lower j)
    (hNest : ∀ i, (port i).IsNestedIn ambient)
    (hPositive : ∀ i j, (port i).lower j < (port i).upper j)
    (hBound : ∀ i j, (port i).upper j - (port i).lower j ≤ (bound : ℤ))
    (hLower : ∀ i j, (port i).lower j = ambient.lower j ∨ (C : ℤ) ≤ (port i).lower j - ambient.lower j)
    (hUpper : ∀ i j, (port i).upper j = ambient.upper j ∨ (C : ℤ) ≤ ambient.upper j - (port i).upper j) :
    ∃ room, NativeRoomGeometry C bound ambient port room := by sorry
