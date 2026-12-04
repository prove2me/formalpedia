-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoSidedCohortComb.physical_disjoint_transverseLead
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:08:53.229493+00:00
-- url     : https://prove2.me/submissions/e11d3190-96cd-4e1f-a509-e6472923cc77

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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_fb.hex_af.Def_RectangleTilingsNativeLeadGuards
import Definitions.hex_b3.hex_e2.Def_RectangleTilingsTwoSidedCohortComb
import Definitions.hex_c2.hex_f4.Def_RectangleTilingsPrivateCohortComb
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_3b.hex_82.Def_RectangleTilingsNetworkTree
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

/-! Private terminal columns for bounded vertically stacked F/G neighborhoods. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton
open ProjectedArray





theorem mem_blockedCohortMeshLabels_of_interval {ι : Type*} {S : Finset ι}
    {B : ι → HalfOpenLatticeBox 3} {T : ℕ} {axis : Fin 3} {t : ι} (ht : t ∈ S)
    {x : ℤ} (hx : (B t).lower axis ≤ x ∧ x < (B t).upper axis) :
    x / gridPitch T ∈ blockedCohortMeshLabels S B T axis :=
  Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_image.mpr ⟨x, Finset.mem_Ico.mpr hx, rfl⟩⟩

theorem gridRoom_interval_ediv (T : ℕ) (hT : 0 < T) (p : Site 3) (j : Fin 3) (x : ℤ)
    (hx : (placedGridRoom T p).lower j ≤ x ∧ x < (placedGridRoom T p).upper j) :
    x / gridPitch T = p j := by
  have hT' : 0 < (T : ℤ) := Int.ofNat_lt.mpr hT
  have hp : 0 < gridPitch T := by dsimp only [gridPitch]; omega
  have hlo : p j ≤ x / gridPitch T := (Int.le_ediv_iff_mul_le hp).mpr hx.1
  have hhi : x / gridPitch T < p j + 1 := (Int.ediv_lt_iff_lt_mul hp).mpr (by
    rw [add_mul, one_mul]
    have hh := hx.2
    change x < p j * gridPitch T + 3 * (T : ℤ) at hh
    dsimp only [gridPitch] at *
    omega)
  omega



namespace PrivateCohortComb

variable {n : ℕ} (W : PrivateCohortComb n)



end PrivateCohortComb









namespace StackedPhysicalExit

variable {T minSpan extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
  {reverse : Fin 3 → Bool} {axis : Fin 3}



















end StackedPhysicalExit











end ContinuousRectangleTilings

end

/-! Exact native lead clearance for the two possible riser orientations. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- A lead reaches a room through its transverse wall. Other risers use
different labels, and the deck is above or below the lead's excluded
height bands. All statements are about the full physical boxes. -/
theorem TwoSidedCohortComb.physical_disjoint_transverseLead_p2mProof_b1a7dd587456 {n : ℕ}
    (W : TwoSidedCohortComb n) (T : ℕ) (hT : 0 < T) (lead : HalfOpenLatticeBox 3) (label : ℤ)
    (hLabel : ∀ x ∈ lead.cells, x 0 / gridPitch T = label)
    (hDeck : W.level ∉ blockedCohortMeshLabels ({()} : Finset Unit) (fun _ => lead) T 2)
    (hMouth : ∀ j, W.label j = label →
      let room := W.skeleton.placedRoom T (PrivateCohortComb.terminal j)
      lead.upper 1 ≤ room.lower 1 ∨ room.upper 1 ≤ lead.lower 1) :
    Disjoint ((W.physical T hT).arena) lead.finsetCells := by
  classical
  let L := W.physical T hT
  have hVertical (j : Fin (n + 1)) (x : Site 3)
      (hx : x ∈ (L.room (PrivateCohortComb.terminal j)).cells ∪ (L.corridor (.inl j)).cells) :
      x 0 / gridPitch T = W.label j ∧
        (L.room (PrivateCohortComb.terminal j)).lower 1 ≤ x 1 ∧
          x 1 < (L.room (PrivateCohortComb.terminal j)).upper 1 := by
    have hTwin (k : Fin 3) (hk : k ≠ 2) :
        (L.corridor (.inl j)).lower k = (L.room (PrivateCohortComb.terminal j)).lower k ∧
        (L.corridor (.inl j)).upper k = (L.room (PrivateCohortComb.terminal j)).upper k := by
      have hSite : W.roomSite (W.linkLow (.inl j)) k =
            W.roomSite (PrivateCohortComb.terminal j) k := by
        by_cases h : W.height j < W.level
        · simp [TwoSidedCohortComb.linkLow, h]
        · rw [TwoSidedCohortComb.linkLow, if_neg h]
          fin_cases k
          · rfl
          · rfl
          · exact (hk rfl).elim
      let p := W.roomSite (W.linkLow (.inl j))
      let q := W.roomSite (PrivateCohortComb.terminal j)
      change Function.update (placedGridRoom T p).lower (2 : Fin 3) _ k = (placedGridRoom T q).lower k ∧
        Function.update (placedGridRoom T p).upper (2 : Fin 3) _ k = (placedGridRoom T q).upper k
      simp only [Function.update_of_ne hk, placedGridRoom]
      exact ⟨congrArg (fun z => z * gridPitch T) hSite,
        congrArg (fun z => z * gridPitch T + 3 * (T : ℤ)) hSite⟩
    rcases hx with hx | hx
    · exact ⟨gridRoom_interval_ediv T hT (W.roomSite (PrivateCohortComb.terminal j)) 0 (x 0) (hx 0), hx 1⟩
    · have he (k : Fin 3) (hk : k ≠ 2) : (L.room (PrivateCohortComb.terminal j)).lower k ≤ x k ∧
          x k < (L.room (PrivateCohortComb.terminal j)).upper k := by
        rw [← (hTwin k hk).1, ← (hTwin k hk).2]
        exact hx k
      exact ⟨gridRoom_interval_ediv T hT (W.roomSite (PrivateCohortComb.terminal j)) 0 (x 0) (he 0 (by decide)),
        he 1 (by decide)⟩
  have hVNo (j : Fin (n + 1)) (x : Site 3) (hx : x ∈ lead.cells)
      (hv : x ∈ (L.room (PrivateCohortComb.terminal j)).cells ∪ (L.corridor (.inl j)).cells) : False := by
    obtain ⟨he, hlo, hhi⟩ := hVertical j x hv
    have hsame : W.label j = label := he.symm.trans (hLabel x hx)
    have hm := hMouth j hsame
    change lead.upper 1 ≤ (L.room (PrivateCohortComb.terminal j)).lower 1 ∨
      (L.room (PrivateCohortComb.terminal j)).upper 1 ≤ lead.lower 1 at hm
    have hy := hx 1
    rcases hm with hm | hm <;> omega
  have hHighRoom (v : PrivateCohortComb.Room n) (hv : W.roomSite v 2 = W.level)
      (x : Site 3) (hx : x ∈ (L.room v).cells) :
      x 2 / gridPitch T = W.level :=
    (gridRoom_interval_ediv T hT (W.roomSite v) 2 (x 2) (hx 2)).trans hv
  have hHighLink (e : PrivateCohortComb.Link n) (he : (2 : Fin 3) ≠ L.axis e)
      (hv : W.roomSite (W.linkLow e) 2 = W.level)
      (x : Site 3) (hx : x ∈ (L.corridor e).cells) :
      x 2 / gridPitch T = W.level := by
    have h := hx 2
    change (W.skeleton.placedLink T e).lower 2 ≤ x 2 ∧ x 2 < (W.skeleton.placedLink T e).upper 2 at h
    change (2 : Fin 3) ≠ W.skeleton.axis e at he
    simp only [placedLink, HalfOpenLatticeBox.axisSlab, Function.update_of_ne he] at h
    exact (gridRoom_interval_ediv T hT (W.roomSite (W.linkLow e)) 2 (x 2) h).trans hv
  have hHighNo (x : Site 3) (hx : x ∈ lead.cells) (he : x 2 / gridPitch T = W.level) : False :=
    hDeck (he ▸ mem_blockedCohortMeshLabels_of_interval (Finset.mem_singleton_self ()) (hx 2))
  apply Finset.disjoint_left.mpr
  intro x hx hLead
  have hLead' := (lead.mem_finsetCells_iff x).mp hLead
  change x ∈ Finset.univ.biUnion (fun c => (L.outerBox c).finsetCells) at hx
  obtain ⟨place | place, _, h⟩ := Finset.mem_biUnion.mp hx
  · rcases place with j | j | j
    · exact hVNo j x hLead' (Or.inl (((L.room (PrivateCohortComb.terminal j)).mem_finsetCells_iff x).mp h))
    · exact hHighNo x hLead' (hHighRoom (.inr (.inl j)) rfl x (((L.room _).mem_finsetCells_iff x).mp h))
    · exact hHighNo x hLead' (hHighRoom (.inr (.inr j)) rfl x (((L.room _).mem_finsetCells_iff x).mp h))
  · rcases place with j | j | j
    · exact hVNo j x hLead' (Or.inr (((L.corridor (.inl j)).mem_finsetCells_iff x).mp h))
    · exact hHighNo x hLead' (hHighLink (.inr (.inl j)) (by change (2 : Fin 3) ≠ 1; decide)
        (by by_cases hh : W.lane j < W.spineY <;> simp [TwoSidedCohortComb.linkLow,
          TwoSidedCohortComb.roomSite, PrivateCohortComb.elbow, PrivateCohortComb.spine, hh])
        x (((L.corridor _).mem_finsetCells_iff x).mp h))
    · exact hHighNo x hLead' (hHighLink (.inr (.inr j)) (by change (2 : Fin 3) ≠ 0; decide)
        rfl x (((L.corridor _).mem_finsetCells_iff x).mp h))





end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoSidedCohortComb.physical_disjoint_transverseLead_p2mProof_b1a7dd587456 := @ContinuousRectangleTilings.TwoSidedCohortComb.physical_disjoint_transverseLead_p2mProof_b1a7dd587456
