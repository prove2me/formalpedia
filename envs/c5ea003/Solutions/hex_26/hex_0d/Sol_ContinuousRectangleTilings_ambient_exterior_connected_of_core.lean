-- Prove2me | solution 1 for ContinuousRectangleTilings.ambient_exterior_connected_of_core
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T04:27:03.678483+00:00
-- url     : https://prove2.me/submissions/97387cf1-6b70-4a7b-be86-8cd5c737a0fc

import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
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
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_0a.hex_2c.Def_RectangleTilingsLatticeShellConnectivity
import Definitions.hex_4f.hex_c3.Def_RectangleTilingsTerminalEscapeConnectivity
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Extend an actual inner planar path chart to its real ambient box.
The exposed free boundary point connects the inner complement to the
literal outer annulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes

theorem ambient_exterior_connected_of_core_p2mProof_236676be27a8 (A B : HalfOpenLatticeBox 2)
    (removed : Set (Site 2)) (hNest : B.IsNestedIn A)
    (hPos : ∀ j, B.lower j < B.upper j)
    (hInset : ∀ j, A.lower j < B.lower j ∧ B.upper j < A.upper j)
    (hRemoved : removed ⊆ B.cells)
    (hConn : RegionPathConnected LatticeUnitAdjacent (B.cells \ removed))
    (p : Site 2) (hp : p ∈ B.cells \ removed) (hFace : p 0 = B.lower 0) :
    RegionPathConnected LatticeUnitAdjacent (A.cells \ removed) ∧
      (A.cells \ removed).Nonempty := by
  let U := A.cells \ removed
  let shell := A.cells \ B.cells
  have hBA : B.cells ⊆ A.cells := fun u hu j =>
    ⟨(hNest j).1.trans (hu j).1, (hu j).2.trans_le (hNest j).2.2⟩
  have hShell : RegionPathConnected LatticeUnitAdjacent shell := by
    intro u v hu hv
    have conv {x : Site 2} (h : x ∈ shell) : x ∈ A.finsetCells \ B.finsetCells :=
      Finset.mem_sdiff.mpr ⟨(A.mem_finsetCells_iff _).mpr h.1, fun hx => h.2 ((B.mem_finsetCells_iff _).mp hx)⟩
    have path := shell_unit_connected A B hNest hPos 0 1 (by decide) false false
      (hInset 0).1 (hInset 1).1 u v (conv hu) (conv hv)
    apply Relation.ReflTransGen.mono ?_ path
    intro x y h
    have hx := Finset.mem_sdiff.mp h.1
    have hy := Finset.mem_sdiff.mp h.2.1
    exact ⟨⟨(A.mem_finsetCells_iff _).mp hx.1, fun hB => hx.2 ((B.mem_finsetCells_iff _).mpr hB)⟩,
      ⟨(A.mem_finsetCells_iff _).mp hy.1, fun hB => hy.2 ((B.mem_finsetCells_iff _).mpr hB)⟩, h.2.2⟩
  have hShellSafe : shell ⊆ U := fun u hu => ⟨hu.1, fun hr => hu.2 (hRemoved hr)⟩
  have hInnerSafe : B.cells \ removed ⊆ U := fun u hu => ⟨hBA hu.1, hu.2⟩
  let q : Site 2 := Function.update p 0 (B.lower 0 - 1)
  have hq : q ∈ shell := by
    refine ⟨?_, ?_⟩
    · intro j
      by_cases hj : j = 0
      · subst j
        simp only [q, Function.update_self]
        have hl := (hInset 0).1
        have hu := (hNest 0).2.2
        have hb := hPos 0
        omega
      · simp only [q, Function.update_of_ne hj]
        exact hBA hp.1 j
    · intro h
      have hh := (h 0).1
      simp only [q, Function.update_self] at hh
      omega
  have hpq : LatticeUnitAdjacent p q := by
    refine ⟨0, Or.inr ?_, ?_⟩
    · simp only [q, Function.update_self, hFace]
      omega
    · intro j hj
      simp only [q, Function.update_of_ne hj]
  have reach (u : Site 2) (hu : u ∈ U) : RegionPath LatticeUnitAdjacent U u q := by
    by_cases hb : u ∈ B.cells
    · exact ((hConn ⟨hb, hu.2⟩ hp).mono (fun _ _ h =>
        ⟨hInnerSafe h.1, hInnerSafe h.2.1, h.2.2⟩)).tail ⟨hInnerSafe hp, hShellSafe hq, hpq⟩
    · exact (hShell ⟨hu.1, hb⟩ hq).mono (fun _ _ h =>
        ⟨hShellSafe h.1, hShellSafe h.2.1, h.2.2⟩)
  refine ⟨?_, p, hInnerSafe hp⟩
  intro u v hu hv
  exact (reach u hu).trans (Relation.ReflTransGen.symmetric
    (fun _ _ ⟨hx, hy, j, hs, he⟩ => ⟨hy, hx, j, hs.symm, fun k hk => (he k hk).symm⟩) (reach v hv))

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.ambient_exterior_connected_of_core_p2mProof_236676be27a8 := @ContinuousRectangleTilings.ambient_exterior_connected_of_core_p2mProof_236676be27a8
