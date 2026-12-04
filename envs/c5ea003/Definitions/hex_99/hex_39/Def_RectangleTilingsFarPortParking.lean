-- Prove2me | Definitions.hex_99.hex_39.Def_RectangleTilingsFarPortParking
-- name    : RectangleTilingsFarPortParking
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:41:20.391367+00:00
-- url     : https://prove2.me/theorems/993929d3-0c86-5a7d-8492-09eeb020b464
-- title:
--   RectangleTilingsFarPortParking

import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Sort
import Definitions.hex_77.hex_45.Def_RectangleTilingsSparseContextTransport
import Definitions.hex_e0.hex_a9.Def_RectangleTilingsBoundaryHeightNormalization
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_27.hex_35.Def_RectangleTilingsPlacedParticleCharge
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_6b.hex_a8.Def_RectangleTilingsParticleParking
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_5c.hex_2a.Def_RectangleTilingsParticleIndexedBoundary
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Park emitted particles away from all future physical work rectangles. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace ContinuousRectangleTilings

open TypedParticle ParticleBoundaryStages ParticleParking SparseDetours

/-- A new far parking boundary retains the exact inventory and literal
types. It clears every bounded forbidden rectangle, even if different
future work rectangles overlap one another. -/
theorem exists_farPortParking {ι : Type*} {a : ℕ} (A : Boundary a) (M : ℕ+) (ha : 0 < a)
    (base : HalfOpenLatticeBox 2) (forbidden : Finset ι) (O : ι → HalfOpenLatticeBox 2)
    (Q N W gap : ℕ) (haW : a ≤ W) (hQ : forbidden.card ≤ Q) (hN : A.anchors.card ≤ N)
    (hO : ∀ i ∈ forbidden, ∀ j, (O i).upper j - (O i).lower j ≤ (W : ℤ))
    (hbase : ∀ j, (threshold Q N W (M : ℕ) gap : ℤ) ≤ base.upper j - base.lower j) :
    ∃ B : Boundary a, B.anchors.card = A.anchors.card ∧ B.inventory M = A.inventory M ∧
      (∀ x ∈ B.anchors, ∃ y ∈ A.anchors, B.height x = A.height y) ∧
      (∀ x ∈ B.anchors, BoundaryMargin a gap base x) ∧
      (∀ x ∈ B.anchors, ∀ i ∈ forbidden, (square a x).SeparatedBy (O i) (gap : ℤ)) ∧
      (∀ x ∈ B.anchors, ∀ y ∈ B.anchors, x ≠ y → (square a x).SeparatedBy (square a y) (gap : ℤ)) := by
  classical
  obtain ⟨anchor, hMod, hMargin, _, hAvoid, hSep⟩ :=
    exists_simultaneous_residue_parking base forbidden O A.anchors (fun _ _ => a) id
      Q N W M gap M.pos hQ hN hO (fun _ _ _ => haW) hbase
  let I : Finset ↥A.anchors := Finset.univ
  have hsquare (p : Site 2) : runGeometryBox p (fun _ : Fin 2 => a) = square a p := rfl
  simp only [hsquare] at hMargin hAvoid hSep
  have hInjective : Function.Injective (fun p : ↥A.anchors => anchor p.val) := by
    intro p q hpq
    change anchor p.val = anchor q.val at hpq
    by_contra hn
    have hd := (hSep p.val p.property q.val q.property (fun he => hn (Subtype.ext he))).disjoint_finsetCells
      (by positivity)
    rw [hpq] at hd
    have hl : anchor q.val ∈ (square a (anchor q.val)).finsetCells := by
      apply ((square a (anchor q.val)).mem_finsetCells_iff _).mpr
      intro j
      have hh : (0 : ℤ) < a := by exact_mod_cast ha
      change anchor q.val j ≤ anchor q.val j ∧ anchor q.val j < anchor q.val j + (a : ℤ)
      exact ⟨le_rfl, by omega⟩
    exact Finset.disjoint_left.mp hd hl hl
  let pos : ↥A.anchors ↪ Site 2 := ⟨_, hInjective⟩
  have hd : (I : Set ↥A.anchors).PairwiseDisjoint (fun p => (square a (pos p)).finsetCells) := by
    intro p _ q _ hpq
    exact (hSep p.val p.property q.val q.property (fun he => hpq (Subtype.ext he))).disjoint_finsetCells
      (by positivity)
  let B := Boundary.ofIndexed a I pos (fun p => A.height p.val) hd
  have hAt (x : Site 2) (hx : x ∈ B.anchors) : ∃ p : ↥A.anchors, pos p = x := by
    obtain ⟨p, _, hp⟩ := Finset.mem_map.mp hx
    exact ⟨p, hp⟩
  refine ⟨B, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (I.map pos).card = A.anchors.card
    rw [Finset.card_map, Finset.card_univ, Fintype.card_coe]
  · dsimp only [B]
    rw [Boundary.ofIndexed_inventory, Boundary.inventory, placedInventory_eq_sum, placedInventory_eq_sum]
    have hI : I = A.anchors.attach := by
      ext p
      exact iff_of_true (Finset.mem_univ _) (Finset.mem_attach _ _)
    rw [hI]
    calc
      _ = ∑ p ∈ A.anchors.attach, inventoryAtom M (anchorAtHeight p.val (A.height p.val : ℤ)) := by
        apply Finset.sum_congr rfl
        intro p _
        change inventoryAtom M (anchorAtHeight (pos p) (A.height p.val : ℤ)) = _
        unfold inventoryAtom
        congr 1
        funext j
        refine Fin.cases rfl (fun i => ?_) j
        change phase M (anchor p.val i) = phase M (p.val i)
        exact phase_congr M (hMod p.val p.property i)
      _ = _ := Finset.sum_attach A.anchors (fun x => inventoryAtom M (anchorAtHeight x (A.height x : ℤ)))
  · intro x hx
    obtain ⟨p, rfl⟩ := hAt x hx
    exact ⟨p.val, p.property, Boundary.ofIndexed_height _ _ _ _ _ _⟩
  · intro x hx
    obtain ⟨p, rfl⟩ := hAt x hx
    exact hMargin p.val p.property
  · intro x hx i hi
    obtain ⟨p, rfl⟩ := hAt x hx
    exact hAvoid p.val p.property i hi
  · intro x hx y hy hne
    obtain ⟨p, rfl⟩ := hAt x hx
    obtain ⟨q, rfl⟩ := hAt y hy
    exact hSep p.val p.property q.val q.property (fun he => hne (congrArg pos (Subtype.ext he)))

end ContinuousRectangleTilings


