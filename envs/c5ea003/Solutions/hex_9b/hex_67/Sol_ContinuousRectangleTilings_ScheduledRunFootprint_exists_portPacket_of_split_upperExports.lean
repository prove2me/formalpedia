-- Prove2me | solution 1 for ContinuousRectangleTilings.ScheduledRunFootprint.exists_portPacket_of_split_upperExports
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:04:01.613032+00:00
-- url     : https://prove2.me/submissions/5de653a5-95b5-4420-a724-efddec9d8a67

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_03.hex_06.Def_RectangleTilingsSplitLongRunExport
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Theorems.hex_c5.hex_fe.Thm_ContinuousRectangleTilings_LongRunExportAt_join_splitExports

/-!
# Exact physical reserve and phase joins for the literal movie

The hypotheses are the local event, stationary and collector compiler
outputs on their actual cells, followed by the arbitrary-height final
cap. The conclusion retains the original physical holes on their exact
supports. No independent inventory balancing or charge erasure is used.
-/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

namespace LiteralMovieChronology

variable {start finish : ℤ} {M : ℕ+} (C : LiteralMovieChronology start finish M)









open ProjectedArray



end LiteralMovieChronology

/-- The literal ambient prism, without a periodicity assumption. -/
theorem literalMovie_ambient_prism (ambient : HalfOpenLatticeBox 4) (movie : Fin 4)
    (start : ℤ) (height : ℕ) (hLo : ambient.lower movie = start)
    (hHi : ambient.upper movie = start + (height : ℤ)) :
    extrudedRegion movie start height (projectedLatticeBox ambient movie).finsetCells = ambient.finsetCells := by
  rw [extrudedRegion_box, extrudedBox_projected_eq_of_normal_endpoints ambient movie start height hLo hHi]



end ContinuousRectangleTilings

end

/-! Install the split source outlets on the already chosen whole run
reserve. The movie keeps a single physical room at the original band. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledRunFootprint

open scoped Classical

theorem exists_portPacket_of_split_upperExports_p2mProof_80e71d9e42a6
    {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4}
    {movie normal : Fin 4} {M bottom top expansion a K : ℕ} {band : EventInterval}
    (F : ScheduledRunFootprint A B movie normal M bottom top expansion band)
    (exit : Fin 3) (hExit : normal.succAbove exit = movie)
    (left right buffer : ℕ) (hLeft : 0 < left) (hRight : 0 < right)
    (hLP : M ∣ left) (hRP : M ∣ right)
    (hStop : B.upper normal = B.lower normal + ((left + right : ℕ) : ℤ))
    (hFloorL : (buffer : ℤ) ≤ (left : ℤ)) (hFloorR : (buffer : ℤ) ≤ (right : ℤ))
    (L : LongRunExportAt P normal (projectedLatticeBox F.reserve normal)
      (projectedLatticeBox B normal) exit (B.lower normal) left a K)
    (R : LongRunExportAt P normal (projectedLatticeBox F.reserve normal)
      (projectedLatticeBox B normal) exit (B.lower normal + (left : ℤ)) right a K)
    (tangent : Fin 3) (guard : ℕ)
    (hWindows : ∀ p q, (L.port p).upper (normal.succAbove tangent) + (guard : ℤ) ≤
      (R.port q).lower (normal.succAbove tangent)) :
    ∃ Q : ScheduledRunPortPacket P A B movie normal M bottom top expansion a (2 * K) band,
      Q.toScheduledRunFootprint = F ∧
      ∃ e : Fin Q.count ≃ (Fin L.count ⊕ Fin R.count),
        (∀ p, Q.port p = Sum.elim L.port R.port (e p)) ∧
        (∀ p, (Q.port p).lower normal < (Q.port p).upper normal ∧
          (M : ℤ) ∣ (Q.port p).upper normal - (Q.port p).lower normal) ∧
        (∀ p, (Q.port p).upper movie = Q.reserve.upper movie) ∧
        (∀ p, (buffer : ℤ) ≤ (Q.port p).lower normal - A.lower normal ∨
          (buffer : ℤ) ≤ A.upper normal - (Q.port p).upper normal) ∧
        (∀ p,
          ((Q.port p).lower normal = B.lower normal ∨ (buffer : ℤ) ≤ (Q.port p).lower normal - B.lower normal) ∧
          ((Q.port p).upper normal = B.upper normal ∨ (buffer : ℤ) ≤ B.upper normal - (Q.port p).upper normal)) ∧
        ∀ p q, (Q.port (e.symm (Sum.inl p))).upper (normal.succAbove tangent) + (guard : ℤ) ≤
          (Q.port (e.symm (Sum.inr q))).lower (normal.succAbove tangent) := by
  let β := Fin L.count ⊕ Fin R.count
  let e : Fin (Fintype.card β) ≃ β := (Fintype.equivFin β).symm
  let ports : β → HalfOpenLatticeBox 4 := Sum.elim L.port R.port
  have hBoth := L.join_splitExports R M hLP hRP hLeft hRight
  dsimp only at hBoth
  obtain ⟨hCount, hN, hW, hPair, hAvoid, hFit, hFill⟩ := hBoth
  have hB : extrudedRegion normal (B.lower normal) (left + right)
      (projectedLatticeBox B normal).finsetCells = B.finsetCells :=
    literalMovie_ambient_prism B normal (B.lower normal) (left + right) rfl hStop
  have hReserve : extrudedRegion normal (B.lower normal) (left + right)
      (projectedLatticeBox F.reserve normal).finsetCells = F.reserve.finsetCells :=
    literalMovie_ambient_prism F.reserve normal (B.lower normal) (left + right)
      F.geometry.normal_exact.1 (F.geometry.normal_exact.2.trans hStop)
  rw [hB] at hAvoid
  rw [hB, hReserve] at hFit hFill
  have hExact : (Finset.univ : Finset (Fin (Fintype.card β))).biUnion (fun p => (ports (e p)).finsetCells) =
      (Finset.univ : Finset β).biUnion (fun j => (ports j).finsetCells) := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨e p, hp⟩
    · rintro ⟨q, hq⟩
      exact ⟨e.symm q, by simpa only [e.apply_symm_apply] using hq⟩
  let Q : ScheduledRunPortPacket P A B movie normal M bottom top expansion a (2 * K) band :=
    { toScheduledRunFootprint := F
      count := Fintype.card β
      port := fun p => ports (e p)
      count_le := hCount
      port_normal := fun p =>
        ⟨(hN (e p)).1, (hN (e p)).2.2.1.trans_eq hStop.symm⟩
      port_minimum := fun p => (hW (e p)).2
      port_disjoint := fun _ _ h => hPair (e.injective.ne h)
      avoids_hole := hExact.symm ▸ hAvoid
      footprint := hExact.symm ▸ hFit
      positive := hExact.symm ▸ hFill }
  refine ⟨Q, rfl, e, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    exact ⟨(hN (e p)).2.1, (hN (e p)).2.2.2⟩
  · intro p
    change (ports (e p)).upper movie = F.reserve.upper movie
    exact Eq.mp (congrArg (fun j : Fin 4 => (ports (e p)).upper j = F.reserve.upper j) hExit) ((hW (e p)).1)
  · intro p
    have hNest := (F.geometry.contains_hole normal)
    have hAmbient := F.geometry.in_ambient normal
    have hOL := F.geometry.normal_exact.1
    have hOR := F.geometry.normal_exact.2
    change (buffer : ℤ) ≤ (ports (e p)).lower normal - A.lower normal ∨
      (buffer : ℤ) ≤ A.upper normal - (ports (e p)).upper normal
    rcases he : e p with l | r
    · right
      change (buffer : ℤ) ≤ A.upper normal - (L.port l).upper normal
      rw [(L.geometry l).2.1]
      have hU := hOR.symm.trans_le hAmbient.2.2
      push_cast at hStop
      omega
    · left
      change (buffer : ℤ) ≤ (R.port r).lower normal - A.lower normal
      rw [(R.geometry r).1]
      have hL := hAmbient.1.trans hOL.le
      omega
  · intro p
    change ((ports (e p)).lower normal = B.lower normal ∨
        (buffer : ℤ) ≤ (ports (e p)).lower normal - B.lower normal) ∧
      ((ports (e p)).upper normal = B.upper normal ∨
        (buffer : ℤ) ≤ B.upper normal - (ports (e p)).upper normal)
    rcases he : e p with l | r
    · change ((L.port l).lower normal = B.lower normal ∨ _) ∧
        ((L.port l).upper normal = B.upper normal ∨ (buffer : ℤ) ≤ B.upper normal - (L.port l).upper normal)
      rw [(L.geometry l).2.1]
      refine ⟨Or.inl (L.geometry l).1, Or.inr ?_⟩
      push_cast at hStop
      omega
    · change ((R.port r).lower normal = B.lower normal ∨
        (buffer : ℤ) ≤ (R.port r).lower normal - B.lower normal) ∧ ((R.port r).upper normal = B.upper normal ∨ _)
      rw [(R.geometry r).1]
      refine ⟨Or.inr (by omega), Or.inl ?_⟩
      rw [(R.geometry r).2.1, hStop, Nat.cast_add]
      ring
  · intro p q
    change (ports (e (e.symm (Sum.inl p)))).upper (normal.succAbove tangent) + (guard : ℤ) ≤
      (ports (e (e.symm (Sum.inr q)))).lower (normal.succAbove tangent)
    rw [e.apply_symm_apply, e.apply_symm_apply]
    exact hWindows p q

end ContinuousRectangleTilings.ScheduledRunFootprint

end

theorem solution : type_of% @ContinuousRectangleTilings.ScheduledRunFootprint.exists_portPacket_of_split_upperExports_p2mProof_80e71d9e42a6 := @ContinuousRectangleTilings.ScheduledRunFootprint.exists_portPacket_of_split_upperExports_p2mProof_80e71d9e42a6
