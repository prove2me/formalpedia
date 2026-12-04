-- Prove2me | solution 1 for ContinuousRectangleTilings.PeriodicSourceSplit.part_normalWallMargins
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T05:01:47.360485+00:00
-- url     : https://prove2.me/submissions/a9aa2708-9cb4-4029-9e2f-0ddfc0c75bfa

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_cc.hex_47.Def_RectangleTilingsPeriodicSourceWallSplit
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_fc.hex_c9.Def_RectangleTilingsPeriodicSourcePrimitiveSplit
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Literal periodic splits keep wall contacts and protect every new endpoint. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings



namespace PeriodicSourceSplit

theorem part_normalWallMargins_p2mProof_a29cb920100d {d : ℕ} {A B : HalfOpenLatticeBox d} {normal : Fin d}
    {M minimum buffer margin : ℕ} (Q : PeriodicSourceSplit A B normal M minimum buffer)
    (hA : B.IsNestedIn A) (hB : ∀ j, B.lower j < B.upper j) (hMin : 0 < minimum)
    (hMargin : margin ≤ minimum) (hWall : B.NormalWallMargins A normal margin)
    (s : Bool) (hs : s ∈ Q.sides) : (Q.part s).NormalWallMargins A normal margin := by
  have hPos (p : Bool) (hp : p ∈ Q.sides) (j : Fin d) : (Q.part p).lower j < (Q.part p).upper j := by
    by_cases hj : j = normal
    · subst j
      exact sub_pos.mp ((Int.natCast_pos.mpr hMin).trans_le (Q.normal_width p hp))
    · rw [(Q.transverse p hp j hj).1, (Q.transverse p hp j hj).2]
      exact hB j
  have hOrder (p q : Bool) (hp : p ∈ Q.sides) (hq : q ∈ Q.sides) (hn : p ≠ q) :
      (Q.part p).upper normal ≤ (Q.part q).lower normal ∨ (Q.part q).upper normal ≤ (Q.part p).lower normal := by
    have hDis : Disjoint (Q.part p).cells (Q.part q).cells := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      exact Finset.disjoint_left.mp (Q.disjoint hp hq hn)
        (((Q.part p).mem_finsetCells_iff x).mpr hx) (((Q.part q).mem_finsetCells_iff x).mpr hy)
    obtain ⟨j, hj | hj⟩ := HalfOpenLatticeBox.separatedBy_zero_of_cells_disjoint (hPos p hp) (hPos q hq) hDis
    · have hj' : j = normal := by
        by_contra h
        rw [(Q.transverse p hp j h).2, (Q.transverse q hq j h).1, add_zero] at hj
        exact (hB j).not_ge hj
      exact Or.inl (by simpa only [hj', add_zero] using hj)
    · have hj' : j = normal := by
        by_contra h
        rw [(Q.transverse q hq j h).2, (Q.transverse p hp j h).1, add_zero] at hj
        exact (hB j).not_ge hj
      exact Or.inr (by simpa only [hj', add_zero] using hj)
  have hlo : B.lower ∈ B.finsetCells := (B.mem_finsetCells_iff _).mpr fun j => ⟨le_rfl, hB j⟩
  let last (j : Fin d) := B.upper j - 1
  have hhi : last ∈ B.finsetCells := (B.mem_finsetCells_iff _).mpr fun j => by
    have hj := hB j
    dsimp only [last]
    omega
  rw [← Q.union_exact] at hlo hhi
  obtain ⟨p, hp, hplo⟩ := Finset.mem_biUnion.mp hlo
  obtain ⟨q, hq, hqhi⟩ := Finset.mem_biUnion.mp hhi
  have hp0 := ((Q.part p).mem_finsetCells_iff _).mp hplo normal
  have hq0 := ((Q.part q).mem_finsetCells_iff _).mp hqhi normal
  have heL : (Q.part p).lower normal = B.lower normal := le_antisymm hp0.1 (Q.nested p hp normal).1
  have heU : (Q.part q).upper normal = B.upper normal := by
    have h := (Q.nested q hq normal).2.2
    dsimp only [last] at hq0
    omega
  have hS := Q.nested s hs normal
  have hAmbient := hA normal
  have hm := Int.ofNat_le.mpr hMargin
  constructor
  · by_cases h : (Q.part s).lower normal = B.lower normal
    · rw [h]; exact hWall.1
    · have hne : p ≠ s := fun e => h (e ▸ heL)
      have hd := hOrder p s hp hs hne
      have hw := Q.normal_width p hp
      have hPositive := hPos s hs normal
      exact Or.inr (by rcases hd with hd | hd <;> omega)
  · by_cases h : (Q.part s).upper normal = B.upper normal
    · rw [h]; exact hWall.2
    · have hne : q ≠ s := fun e => h (e ▸ heU)
      have hd := hOrder q s hq hs hne
      have hw := Q.normal_width q hq
      have hPositive := hPos s hs normal
      exact Or.inr (by rcases hd with hd | hd <;> omega)

end PeriodicSourceSplit



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.PeriodicSourceSplit.part_normalWallMargins_p2mProof_a29cb920100d := @ContinuousRectangleTilings.PeriodicSourceSplit.part_normalWallMargins_p2mProof_a29cb920100d
