-- Prove2me | Definitions.hex_1c.hex_80.Def_RectangleTilingsSidePortPlacement
-- name    : RectangleTilingsSidePortPlacement
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:30:30.463309+00:00
-- url     : https://prove2.me/theorems/1c801043-356c-5779-93db-9bdc0f2fb1d5
-- title:
--   RectangleTilingsSidePortPlacement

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
import Mathlib.Data.Nat.Find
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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_eb.hex_01.Def_RectangleTilingsSidePortEmission
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-!
# Placement of physical side-port carriers

The carrier touches the original side face and has exactly `3 * M`
macro squares per coordinate. The physical footprint is recovered by
literal grid cuts. A bounded vertical event cluster converts the
original three-dimensional separation into horizontal carrier gaps.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open TypedParticle ParticleBoundaryStages SparseDetours





















def sidePortEvent (z : ℤ) (depth : ℕ) : EventInterval :=
  ⟨z, z + (depth : ℤ), le_add_of_nonneg_right (Int.natCast_nonneg _)⟩



/-- Two literal ports in the same bounded cluster must separate along
a horizontal axis once the prescribed gap exceeds the physical hull. -/
theorem sidePort_horizontalClear_of_cluster {ι : Type*} (ports : Finset ι)
    (F : ι → HalfOpenLatticeBox 2) (level : ι → ℤ) (depth : ι → ℕ)
    {p q : ι} (hp : p ∈ ports) (hq : q ∈ ports) (G : ℤ)
    (hG : ((eventPhysicalHull (fun j => sidePortEvent (level j) (depth j)) ports).width : ℤ) < G)
    (hSep : sourceWindowsClear G (tailPrismBox (level p) (depth p) (F p))
      (tailPrismBox (level q) (depth q) (F q))) :
    sourceWindowsClear G (F p) (F q) := by
  obtain ⟨i, hi⟩ := hSep
  refine Fin.cases ?_ (fun j hj => ⟨j, hj⟩) i hi
  intro h
  let E := eventPhysicalHull (fun j => sidePortEvent (level j) (depth j)) ports
  have hp' := inside_eventPhysicalHull (fun j => sidePortEvent (level j) (depth j)) hp
  have hq' := inside_eventPhysicalHull (fun j => sidePortEvent (level j) (depth j)) hq
  change (E.width : ℤ) < G at hG
  rw [EventInterval.width_cast] at hG
  change E.lower ≤ level p ∧ level p + (depth p : ℤ) ≤ E.upper at hp'
  change E.lower ≤ level q ∧ level q + (depth q : ℤ) ≤ E.upper at hq'
  change level p + (depth p : ℤ) + G ≤ level q ∨ level q + (depth q : ℤ) + G ≤ level p at h
  have hPosP := Int.natCast_nonneg (depth p)
  have hPosQ := Int.natCast_nonneg (depth q)
  rcases h with h | h <;> omega





end ContinuousRectangleTilings


