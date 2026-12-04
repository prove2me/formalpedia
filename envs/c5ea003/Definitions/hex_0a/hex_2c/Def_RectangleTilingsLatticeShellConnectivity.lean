-- Prove2me | Definitions.hex_0a.hex_2c.Def_RectangleTilingsLatticeShellConnectivity
-- name    : RectangleTilingsLatticeShellConnectivity
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:58:12.692478+00:00
-- url     : https://prove2.me/theorems/0a2cbdd2-3e5f-53cf-b030-423ecd717135
-- title:
--   RectangleTilingsLatticeShellConnectivity

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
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
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
import Definitions.hex_4f.hex_c3.Def_RectangleTilingsTerminalEscapeConnectivity
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Literal unit-step paths in clipped rectangular annuli in any dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings.TerminalEscapes

private theorem lattice_adjacent_symm {d : ℕ} {u v : Site d} (h : LatticeUnitAdjacent u v) :
    LatticeUnitAdjacent v u := by
  obtain ⟨j, hj, he⟩ := h
  exact ⟨j, hj.symm, fun i hi => (he i hi).symm⟩

private theorem face_neighbors {d : ℕ} (A B : HalfOpenLatticeBox d) (axis : Fin d)
    (hA : ∀ j, A.lower j < A.upper j) (hB : ∀ j, B.lower j < B.upper j)
    (hFace : A.upper axis = B.lower axis)
    (hOther : ∀ j ≠ axis, A.lower j = B.lower j ∧ A.upper j = B.upper j) :
    ∃ u ∈ A.finsetCells, ∃ v ∈ B.finsetCells, LatticeUnitAdjacent u v := by
  classical
  let u := Function.update A.lower axis (A.upper axis - 1)
  let v := Function.update A.lower axis (B.lower axis)
  refine ⟨u, ?_, v, ?_, axis, Or.inl ?_, ?_⟩
  · rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    intro j
    by_cases hj : j = axis
    · subst j
      simp only [u, Function.update_self]
      have hh := hA axis
      omega
    · simp only [u, Function.update_of_ne hj]
      exact ⟨le_rfl, hA j⟩
  · rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    intro j
    by_cases hj : j = axis
    · subst j
      simp only [v, Function.update_self]
      exact ⟨le_rfl, hB axis⟩
    · simp only [v, Function.update_of_ne hj]
      rw [(hOther j hj).1]
      exact ⟨le_rfl, hB j⟩
  · simp only [u, v, Function.update_self]
    omega
  · intro j hj
    simp only [u, v, Function.update_of_ne hj]

private theorem annular_neighbors {d : ℕ} {outer inner : HalfOpenLatticeBox d}
    {c e : Fin d → Option Bool} (h : AnnularGridAdjacent outer inner c e) :
    ∃ u ∈ (annularGridCell outer inner c).finsetCells,
      ∃ v ∈ (annularGridCell outer inner e).finsetCells, LatticeUnitAdjacent u v := by
  obtain ⟨axis, hf, ho⟩ := annularGridAdjacent_share_face h
  rcases hf with hf | hf
  · exact face_neighbors _ _ axis h.1.1 h.2.1.1 hf ho
  · obtain ⟨v, hv, u, hu, hAdj⟩ := face_neighbors _ _ axis h.2.1.1 h.1.1 hf
      (fun j hj => ⟨(ho j hj).1.symm, (ho j hj).2.symm⟩)
    exact ⟨u, hu, v, hv, lattice_adjacent_symm hAdj⟩

/-- The literal complement of a rectangular hole is lattice-connected
when it leaves a positive gap in each of two distinct directions. Contacts
with the other faces, including corners, are allowed. -/
theorem shell_unit_connected {d : ℕ} (outer inner : HalfOpenLatticeBox d)
    (hNest : inner.IsNestedIn outer) (hInner : ∀ j, inner.lower j < inner.upper j)
    (j k : Fin d) (hjk : j ≠ k) (sideJ sideK : Bool)
    (hJ : (annularGridInterval outer inner j (some sideJ)).1 <
      (annularGridInterval outer inner j (some sideJ)).2)
    (hK : (annularGridInterval outer inner k (some sideK)).1 <
      (annularGridInterval outer inner k (some sideK)).2)
    (u v : Site d) (hu : u ∈ outer.finsetCells \ inner.finsetCells)
    (hv : v ∈ outer.finsetCells \ inner.finsetCells) :
    Relation.ReflTransGen (RegionUnitAdjacent (outer.finsetCells \ inner.finsetCells)) u v := by
  classical
  let U := outer.finsetCells \ inner.finsetCells
  have hSub (c : Fin d → Option Bool) (hc : AnnularGridValid outer inner c) :
      (annularGridCell outer inner c).finsetCells ⊆ U := by
    intro z hz
    rw [show U = _ from (annularGridCells_cover hNest).symm]
    exact Finset.mem_biUnion.mpr ⟨c, (mem_annularGridChoices _ _ _).mpr hc, hz⟩
  have hBoxPath (c : Fin d → Option Bool) (hc : AnnularGridValid outer inner c)
      {x z : Site d} (hx : x ∈ (annularGridCell outer inner c).finsetCells)
      (hz : z ∈ (annularGridCell outer inner c).finsetCells) :
      Relation.ReflTransGen (RegionUnitAdjacent U) x z := by
    apply Relation.ReflTransGen.mono ?_ ((annularGridCell outer inner c).unit_connected
      (((annularGridCell outer inner c).mem_finsetCells_iff x).mp hx)
      (((annularGridCell outer inner c).mem_finsetCells_iff z).mp hz))
    intro x z h
    exact ⟨hSub c hc (((annularGridCell outer inner c).mem_finsetCells_iff x).mpr h.1),
      hSub c hc (((annularGridCell outer inner c).mem_finsetCells_iff z).mpr h.2.1), h.2.2⟩
  rw [← annularGridCells_cover hNest] at hu hv
  obtain ⟨c, hc, hcu⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨e, he, hev⟩ := Finset.mem_biUnion.mp hv
  have hcv := (mem_annularGridChoices _ _ _).mp hc
  have hev' := (mem_annularGridChoices _ _ _).mp he
  have hPath := annularGrid_connected hInner j k hjk sideJ sideK hJ hK c e hcv hev'
  have hLift : ∀ {e}, Relation.ReflTransGen (AnnularGridAdjacent outer inner) c e →
      ∀ {v}, v ∈ (annularGridCell outer inner e).finsetCells →
      Relation.ReflTransGen (RegionUnitAdjacent U) u v := by
    intro e hp
    induction hp with
    | refl => exact fun hv => hBoxPath c hcv hcu hv
    | @tail c' e _ hCE ih =>
      intro v hv
      obtain ⟨x, hx, z, hz, hXZ⟩ := annular_neighbors hCE
      exact ((ih hx).tail ⟨hSub c' hCE.1 hx, hSub e hCE.2.1 hz, hXZ⟩).trans
        (hBoxPath e hCE.2.1 hz hv)
  exact hLift hPath hev

end ContinuousRectangleTilings.TerminalEscapes


