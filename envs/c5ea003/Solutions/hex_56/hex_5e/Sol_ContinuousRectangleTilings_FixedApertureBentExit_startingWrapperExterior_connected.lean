-- Prove2me | solution 1 for ContinuousRectangleTilings.FixedApertureBentExit.startingWrapperExterior_connected
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:41:52.296924+00:00
-- url     : https://prove2.me/submissions/76be012a-f42a-43fb-93fd-d9de50e8df6d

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_62.hex_c0.Def_RectangleTilingsNetworkOpenCornerExterior
import Definitions.hex_d1.hex_dc.Def_RectangleTilingsStartingCollarProjectedWrapper
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_b9.hex_f5.Def_RectangleTilingsOpenCornerGridPorts
import Definitions.hex_42.hex_84.Def_RectangleTilingsOpenCornerExitLinks
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Theorems.hex_a8.hex_bf.Thm_ContinuousRectangleTilings_StackedPhysicalExit_exists_bentTrack_detourEnvelope
import Theorems.hex_4e.hex_95.Thm_ContinuousRectangleTilings_HalfOpenLatticeBox_prismObstacle_complement_connected
import Theorems.hex_64.hex_dd.Thm_ContinuousRectangleTilings_OpenCornerDownSet_complement_connected_with_entry_margins

/-!
# Open-corner absorption arenas

The two actual terminals of a hole use disjoint open arms. The
orientation can change independently on each base coordinate, allowing
literal contact at mixed upper and lower outer faces.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

















namespace OpenCornerArenas















end OpenCornerArenas













theorem openCornerArenas_hull_cover (anchor : Site 3) (reverse : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (hL : ∀ j, f j ≤ L j) :
    let A := openCornerArenas anchor reverse f L
    let H := openCornerHull anchor reverse (openCornerReach f L)
    A.carrier.finsetCells ⊆ H.finsetCells ∧ A.fArena.finsetCells ⊆ H.finsetCells ∧ A.gArena ⊆ H.finsetCells := by
  have hy : (f 1 : ℤ) ≤ L 1 := Int.ofNat_le.mpr (hL 1)
  have hz : (f 2 : ℤ) ≤ L 2 := Int.ofNat_le.mpr (hL 2)
  have hx : (f 0 : ℤ) ≤ L 0 := Int.ofNat_le.mpr (hL 0)
  have hy0 : (0 : ℤ) ≤ f 1 := Int.natCast_nonneg _
  have he : openCornerHull anchor reverse (openCornerReach f L) =
      openCornerRect anchor reverse 0 (L 0) 0 ((L 1 : ℤ) + f 1) 0 (L 2) := by
    unfold openCornerHull openCornerRect
    congr 1
    · funext j
      fin_cases j <;> rfl
    · funext j
      fin_cases j <;> simp [openCornerReach]
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    rw [he]
    simp [openCornerArenas, mem_openCornerRect] at hu ⊢
    omega
  · intro u hu
    rw [he]
    simp [openCornerArenas, mem_openCornerRect] at hu ⊢
    omega
  · intro u hu
    rw [he]
    simp [OpenCornerArenas.gArena, openCornerArenas, mem_openCornerRect] at hu ⊢
    omega









































end ContinuousRectangleTilings

end

/-!
# The exterior at an open-corner physical node

The union of its actual F and G arenas is downward closed in the
oriented positive orthant. Every exterior point can move to the common
far corner within the upward orthant starting at that point.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings









theorem mem_openCornerNode (anchor : Site 3) (reverse : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (hL : ∀ j, f j ≤ L j) (u : Site 3) :
    u ∈ openCornerNode anchor reverse f L ↔
      let v := openCornerCoordinate anchor reverse u
      (∀ j, 0 ≤ v j) ∧
      ((v 0 < L 0 ∧ v 1 < f 1 ∧ v 2 < f 2) ∨
        (v 0 < f 0 ∧ v 1 < (L 1 : ℤ) + f 1 ∧ v 2 < f 2) ∨
        (v 0 < f 0 ∧ v 1 < L 1 ∧ v 2 < L 2)) := by
  have hx : (f 0 : ℤ) ≤ L 0 := Int.ofNat_le.mpr (hL 0)
  have hy : (f 1 : ℤ) ≤ L 1 := Int.ofNat_le.mpr (hL 1)
  have hz : (f 2 : ℤ) ≤ L 2 := Int.ofNat_le.mpr (hL 2)
  simp [openCornerNode, OpenCornerArenas.gArena, openCornerArenas, mem_openCornerRect,
    Fin.forall_fin_succ]
  omega

theorem openCornerNode_downSet (anchor : Site 3) (reverse : Fin 3 → Bool)
    (f L : Fin 3 → ℕ) (hL : ∀ j, f j ≤ L j) :
    OpenCornerDownSet anchor reverse (openCornerNode anchor reverse f L) := by
  intro p q hp hq hmono
  rw [mem_openCornerNode anchor reverse f L hL] at hp ⊢
  exact ⟨hq, hp.2.imp
    (fun hp => ⟨lt_of_le_of_lt (hmono 0) hp.1, lt_of_le_of_lt (hmono 1) hp.2.1,
      lt_of_le_of_lt (hmono 2) hp.2.2⟩)
    (fun hp => hp.imp
      (fun hp => ⟨lt_of_le_of_lt (hmono 0) hp.1, lt_of_le_of_lt (hmono 1) hp.2.1,
        lt_of_le_of_lt (hmono 2) hp.2.2⟩)
      (fun hp => ⟨lt_of_le_of_lt (hmono 0) hp.1, lt_of_le_of_lt (hmono 1) hp.2.1,
        lt_of_le_of_lt (hmono 2) hp.2.2⟩))⟩



end ContinuousRectangleTilings

end

/-! Exceptional local exterior charts with zero, one or two actual native exits. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace ContinuousRectangleTilings



namespace OpenCornerExteriorMode





private theorem empty_hull_cells (a : Site 3) (s : Fin 3 → Bool) :
    (openCornerHull a s 0).finsetCells = ∅ := by
  ext u
  simp only [openCornerHull, mem_openCornerBox, Finset.notMem_empty, iff_false]
  intro h
  have h0 := h 0
  simp at h0
  omega

theorem nativeObstacle_parked (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) :
    parked.nativeObstacle a s f L = (openCornerArenas a s f L).footprint.finsetCells := by
  ext u
  simp [nativeObstacle, obstacleBoxes, empty_hull_cells, Fin.exists_fin_succ]

theorem nativeObstacle_ending (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) :
    ending.nativeObstacle a s f L = (openCornerArenas a s f L).fArena.finsetCells := by
  ext u
  simp [nativeObstacle, obstacleBoxes, empty_hull_cells, Fin.exists_fin_succ]

private theorem nativeObstacle_starting_eq_carrier_arm (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) :
    startingParked.nativeObstacle a s f L = (openCornerArenas a s f L).carrier.finsetCells ∪
      (openCornerArenas a s f L).gArm.finsetCells := by
  ext u
  simp [nativeObstacle, obstacleBoxes, empty_hull_cells, Fin.exists_fin_succ]

theorem nativeObstacle_startingParked (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (hL : ∀ j, f j ≤ L j) :
    startingParked.nativeObstacle a s f L = (openCornerArenas a s f L).footprint.finsetCells ∪
      (openCornerArenas a s f L).gArena := by
  let A := openCornerArenas a s f L
  have h := openCornerArenas_partitions a s f L hL
  have he : startingParked.nativeObstacle a s f L = A.carrier.finsetCells ∪ A.gArm.finsetCells :=
    nativeObstacle_starting_eq_carrier_arm a s f L
  rw [he, ← h.gArena_split, h.gTerminal_eq]
  ext u
  have hF : u ∈ A.footprint.finsetCells → u ∈ A.carrier.finsetCells := fun hu => h.footprint_inCarrier hu
  simp only [Finset.mem_union, Finset.mem_sdiff]
  tauto

theorem nativeObstacle_both (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) :
    (startAndEnd.nativeObstacle a s f L : Set (Site 3)) = openCornerNode a s f L := by
  ext u
  simp [nativeObstacle, obstacleBoxes, openCornerNode, OpenCornerArenas.gArena, Fin.exists_fin_succ]

private theorem union_downSet (a : Site 3) (s : Fin 3 → Bool) {U V : Set (Site 3)}
    (hU : OpenCornerDownSet a s U) (hV : OpenCornerDownSet a s V) :
    OpenCornerDownSet a s (U ∪ V) := by
  intro p q hp hq hle
  rcases hp with h | h
  · exact Or.inl (hU h hq hle)
  · exact Or.inr (hV h hq hle)

private theorem originBox_downSet (a : Site 3) (s : Fin 3 → Bool) (r : Site 3) :
    OpenCornerDownSet a s ((openCornerBox a s 0 r).finsetCells : Set (Site 3)) := by
  intro p q hp hq hle
  change p ∈ (openCornerBox a s 0 r).finsetCells at hp
  change q ∈ (openCornerBox a s 0 r).finsetCells
  rw [mem_openCornerBox] at hp ⊢
  exact fun j => ⟨hq j, (hle j).trans_lt (hp j).2⟩

private theorem originRect_downSet (a : Site 3) (s : Fin 3 → Bool) (x y z : ℤ) :
    OpenCornerDownSet a s ((openCornerRect a s 0 x 0 y 0 z).finsetCells : Set (Site 3)) := by
  have h : (![0, 0, 0] : Site 3) = 0 := by funext j; fin_cases j <;> rfl
  rw [openCornerRect, h]
  exact originBox_downSet _ _ _

theorem nativeObstacle_downSet (mode : OpenCornerExteriorMode) (a : Site 3) (s : Fin 3 → Bool)
    (f L : Fin 3 → ℕ) (hL : ∀ j, f j ≤ L j) :
    OpenCornerDownSet a s (mode.nativeObstacle a s f L : Set (Site 3)) := by
  cases mode
  · rw [nativeObstacle_parked]
    exact originRect_downSet _ _ _ _ _
  · rw [nativeObstacle_ending]
    exact originRect_downSet _ _ _ _ _
  · have h : (startingParked.nativeObstacle a s f L : Set (Site 3)) =
        ((openCornerRect a s 0 (f 0) 0 (L 1) 0 (L 2)).finsetCells : Set (Site 3)) ∪
        ((openCornerRect a s 0 (f 0) 0 ((L 1 : ℤ) + f 1) 0 (f 2)).finsetCells : Set (Site 3)) := by
      ext u
      have hz : (f 2 : ℤ) ≤ L 2 := Int.ofNat_le.mpr (hL 2)
      rw [nativeObstacle_starting_eq_carrier_arm]
      simp only [Finset.mem_coe, Finset.mem_union, Set.mem_union, openCornerArenas, mem_openCornerRect]
      omega
    rw [h]
    exact union_downSet _ _ (originRect_downSet _ _ _ _ _) (originRect_downSet _ _ _ _ _)
  · rw [nativeObstacle_both]
    exact openCornerNode_downSet a s f L hL

theorem nativeObstacle_subset_full (mode : OpenCornerExteriorMode) (a : Site 3) (s : Fin 3 → Bool)
    (f L : Fin 3 → ℕ) (hL : ∀ j, f j ≤ L j) :
    (mode.nativeObstacle a s f L : Set (Site 3)) ⊆ openCornerNode a s f L := by
  let A := openCornerArenas a s f L
  have hSplit := (openCornerArenas_partitions a s f L hL).fArena_split
  have hFoot : A.footprint.finsetCells ⊆ A.fArena.finsetCells := by
    rw [← hSplit]
    exact Finset.subset_union_left
  have hF : (A.fArena.finsetCells : Set (Site 3)) ⊆ openCornerNode a s f L :=
    fun _ hu => Finset.mem_union_left _ hu
  cases mode
  · rw [nativeObstacle_parked]
    exact fun _ hu => hF (hFoot hu)
  · rw [nativeObstacle_ending]
    exact hF
  · rw [nativeObstacle_startingParked _ _ _ _ hL]
    intro u hu
    exact (Finset.mem_union.mp hu).elim (fun h => hF (hFoot h)) (Finset.mem_union_right _)
  · rw [nativeObstacle_both]







end OpenCornerExteriorMode

















































end ContinuousRectangleTilings

end

/-! Detours around a planar track confined to a vertical band. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings







/-- A prismatic track can be removed with detours inside its envelope.
A literal attachment to a previously removed room is allowed through
the condition on touching sites outside the envelope. -/
theorem HalfOpenLatticeBox.ambient_sdiff_prismObstacle_connected
    (B : HalfOpenLatticeBox 3) (i : Fin 3) (lo hi : ℤ) (H : Set (Site 3))
    (hInvariant : ∀ x z, Function.update x i z ∈ H ↔ x ∈ H)
    (hLo : B.lower i < lo) (hHi : hi < B.upper i) (hBand : lo ≤ hi)
    (w : Site 3) (hw : w ∈ B.cells) (hVacant : w ∉ H)
    (ambient : Set (Site 3)) (hAmbient : RegionPathConnected WireGridAdjacent ambient) :
    let O := {x : Site 3 | x ∈ H ∧ lo ≤ x i ∧ x i < hi}
    B.cells \ O ⊆ ambient →
    (∀ x ∈ ambient \ O, ∀ y ∈ O ∩ ambient, WireGridAdjacent x y → x ∈ B.cells) →
    RegionPathConnected WireGridAdjacent (ambient \ O) := by
  intro O hCollar hTouch
  apply regionPathConnected_sdiff_of_collar (fun _ _ h => h.symm) hAmbient
    (B.prismObstacle_complement_connected i lo hi H hInvariant hLo hHi hBand w hw hVacant)
    ⟨w, hw, fun h => hVacant h.1⟩
    (fun _ h => ⟨hCollar h, h.2⟩)
  intro x y hx hy hY hxy
  exact ⟨hTouch x hx y ⟨hY, hy⟩ hxy, hx.2⟩

/-- Membership in a union of boxes in the same normal band separates
into membership in a planar cross section and the actual normal interval. -/
theorem prismUnion_exact {ι : Type*} (S : Finset ι) (B : ι → HalfOpenLatticeBox 3)
    (i : Fin 3) (lo hi : ℤ)
    (hBand : ∀ t ∈ S, (B t).lower i = lo ∧ (B t).upper i = hi) :
    let H := {x : Site 3 | ∃ t ∈ S, ∀ j ≠ i, (B t).lower j ≤ x j ∧ x j < (B t).upper j}
    (∀ x z, Function.update x i z ∈ H ↔ x ∈ H) ∧
      (∀ x, x ∈ S.biUnion (fun t => (B t).finsetCells) ↔ x ∈ H ∧ lo ≤ x i ∧ x i < hi) := by
  intro H
  refine ⟨?_, ?_⟩
  · intro x z
    change (∃ t ∈ S, ∀ j ≠ i, (B t).lower j ≤ Function.update x i z j ∧
      Function.update x i z j < (B t).upper j) ↔
      (∃ t ∈ S, ∀ j ≠ i, (B t).lower j ≤ x j ∧ x j < (B t).upper j)
    constructor
    · rintro ⟨t, ht, hx⟩
      exact ⟨t, ht, fun j hj => by simpa only [Function.update_of_ne hj] using hx j hj⟩
    · rintro ⟨t, ht, hx⟩
      exact ⟨t, ht, fun j hj => by simpa only [Function.update_of_ne hj] using hx j hj⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨t, ht, h⟩ := Finset.mem_biUnion.mp hx
      have hb := ((B t).mem_finsetCells_iff x).mp h
      exact ⟨⟨t, ht, fun j _ => hb j⟩, by simpa only [(hBand t ht).1, (hBand t ht).2] using hb i⟩
    · rintro ⟨⟨t, ht, hx⟩, hz⟩
      refine Finset.mem_biUnion.mpr ⟨t, ht, ((B t).mem_finsetCells_iff x).mpr (fun j => ?_)⟩
      by_cases hj : j = i
      · subst j
        simpa only [(hBand t ht).1, (hBand t ht).2] using hz
      · exact hx j hj

/-- With a unit gap on all other faces, a neighbor outside the
envelope can only cross the literal attached face. -/
theorem HalfOpenLatticeBox.neighbour_mem_or_attachedFace
    (B : HalfOpenLatticeBox 3) (axis : Fin 3) (upperFace : Bool) (O : Set (Site 3))
    (hNested : O ⊆ B.cells)
    (hLower : ∀ y ∈ O, ∀ j, (j ≠ axis ∨ upperFace = true) → B.lower j < y j)
    (hUpper : ∀ y ∈ O, ∀ j, (j ≠ axis ∨ upperFace = false) → y j + 1 < B.upper j)
    {x y : Site 3} (hy : y ∈ O) (hxy : WireGridAdjacent x y) :
    x ∈ B.cells ∨ ((if upperFace then x axis = B.upper axis else x axis + 1 = B.lower axis) ∧
      ∀ j ≠ axis, x j = y j) := by
  obtain ⟨i, hStep, hEq⟩ := hxy
  have hY := hNested hy
  by_cases hx : x ∈ B.cells
  · exact Or.inl hx
  · have hFail : ¬ (B.lower i ≤ x i ∧ x i < B.upper i) := by
      intro hi
      apply hx
      intro j
      by_cases hj : j = i
      · subst j; exact hi
      · rw [hEq j hj]
        exact hY j
    have hi : i = axis := by
      by_contra hn
      have hl := hLower y hy i (Or.inl hn)
      have hu := hUpper y hy i (Or.inl hn)
      rcases hStep with h | h <;> exact hFail ⟨by omega, by omega⟩
    subst i
    refine Or.inr ⟨?_, hEq⟩
    have hyA := hY axis
    cases upperFace
    · have hU := hUpper y hy axis (Or.inr rfl)
      simp only [Bool.false_eq_true, if_false]
      rcases hStep with h | h <;> omega
    · have hL := hLower y hy axis (Or.inr rfl)
      simp only [if_true]
      rcases hStep with h | h <;> omega

end ContinuousRectangleTilings

end

/-! Literal paths around staggered two-segment native exit tracks. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton

theorem StackedPhysicalExit.bentTrack_is_prism {T minSpan extra : ℕ}
    {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {axis : Fin 3}
    (E : StackedPhysicalExit T minSpan extra F f L s axis)
    (q : Site 3) (j : Fin 3) (hAxis : (2 : Fin 3) ≠ axis) (hJ : (2 : Fin 3) ≠ j)
    (hQ : q 2 = E.site 2) :
    ∃ H : Set (Site 3),
      (∀ x z, Function.update x 2 z ∈ H ↔ x ∈ H) ∧
      (∀ x, x ∈ E.bentTrackCells q j ↔ x ∈ H ∧
        (placedGridRoom T E.site).lower 2 ≤ x 2 ∧ x 2 < (placedGridRoom T E.site).upper 2) := by
  classical
  let boxes : Fin 4 → HalfOpenLatticeBox 3 :=
    ![E.outerLink, placedGridRoom T E.site, placedGridBend T E.site q j (s j) false, placedGridRoom T q]
  let U := Finset.univ.biUnion (fun k => (boxes k).finsetCells)
  have hWindow (k : Fin 4) :
      (boxes k).lower 2 = (placedGridRoom T E.site).lower 2 ∧
      (boxes k).upper 2 = (placedGridRoom T E.site).upper 2 := by
    obtain ⟨hLo, hHi, _, _⟩ := E.profile.transverse 2 hAxis
    fin_cases k
    · exact ⟨hLo.symm, hHi.symm⟩
    · exact ⟨rfl, rfl⟩
    · simp [boxes, placedGridBend, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hJ]
    · simp [boxes, placedGridRoom, hQ]
  let H := {x : Site 3 | ∃ t ∈ (Finset.univ : Finset (Fin 4)), ∀ k ≠ (2 : Fin 3),
    (boxes t).lower k ≤ x k ∧ x k < (boxes t).upper k}
  obtain ⟨hInv, hU⟩ := prismUnion_exact (Finset.univ : Finset (Fin 4)) boxes 2
    ((placedGridRoom T E.site).lower 2) ((placedGridRoom T E.site).upper 2) (fun k _ => hWindow k)
  refine ⟨H, hInv, fun x => ?_⟩
  have hEq : U = E.bentTrackCells q j := by
    ext u
    simp only [U, Finset.mem_biUnion, Finset.mem_univ, true_and, StackedPhysicalExit.bentTrackCells,
      Finset.mem_union]
    constructor
    · rintro ⟨k, hk⟩
      fin_cases k
      · exact Or.inl (Or.inl (Or.inl hk))
      · exact Or.inl (Or.inl (Or.inr hk))
      · exact Or.inl (Or.inr hk)
      · exact Or.inr hk
    · rintro (((hx | hx) | hx) | hx)
      · exact ⟨0, hx⟩
      · exact ⟨1, hx⟩
      · exact ⟨2, hx⟩
      · exact ⟨3, hx⟩
  rw [← hEq]
  exact hU x

/-- Remove one physical bent track. The literal obstacle touches its
local enclosure on its native face only. That face's incident sites
are already unavailable, such as when the native node was removed. -/
theorem StackedPhysicalExit.ambient_sdiff_bentTrack_connected {T minSpan extra : ℕ}
    {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {axis : Fin 3}
    (E : StackedPhysicalExit T minSpan extra F f L s axis)
    (q : Site 3) (j : Fin 3) (hJ : (2 : Fin 3) ≠ j) (hAxis : (2 : Fin 3) ≠ axis)
    (hJA : j ≠ axis) (hQ : q 2 = E.site 2) (hT : 0 < T)
    (B : HalfOpenLatticeBox 3) (hPositive : ∀ k, B.lower k < B.upper k)
    (ambient : Set (Site 3)) (hAmbient : RegionPathConnected WireGridAdjacent ambient) :
    let O := (E.bentTrackCells q j : Set (Site 3))
    let lower := (placedGridRoom T E.site).lower 2
    let upper := (placedGridRoom T E.site).upper 2
    O ⊆ B.cells →
    B.lower 2 < lower → upper < B.upper 2 →
    (∀ y ∈ O, ∀ k, (k ≠ axis ∨ s axis = true) → B.lower k < y k) →
    (∀ y ∈ O, ∀ k, (k ≠ axis ∨ s axis = false) → y k + 1 < B.upper k) →
    (B.cells \ O ⊆ ambient) →
    (∀ x y, y ∈ O → (if s axis then x axis = B.upper axis else x axis + 1 = B.lower axis) →
      (∀ k ≠ axis, x k = y k) → WireGridAdjacent x y → x ∉ ambient) →
    RegionPathConnected WireGridAdjacent (ambient \ O) := by
  intro O lower upper hNested hLo hHi hLower hUpper hCollar hTouch
  obtain ⟨H, hInv, hPrism⟩ := E.bentTrack_is_prism q j hAxis hJ hQ
  let Z := {x : Site 3 | x ∈ H ∧ lower ≤ x 2 ∧ x 2 < upper}
  have he : O = Z := Set.ext hPrism
  have hBand : lower < upper := by
    have ht : (0 : ℤ) < T := Int.ofNat_lt.mpr hT
    dsimp [lower, upper, placedGridRoom]
    omega
  have hVacant : B.lower ∉ H := by
    intro h
    let x := Function.update B.lower 2 lower
    have hx : x ∈ Z := ⟨(hInv _ _).mpr h, by simp [x], by simpa [x] using hBand⟩
    have hgap := hLower x (he.symm ▸ hx) j (Or.inl hJA)
    simp [x, Function.update_of_ne hJ.symm] at hgap
  rw [he]
  apply B.ambient_sdiff_prismObstacle_connected 2 lower upper H hInv hLo hHi hBand.le
    B.lower (fun k => ⟨le_rfl, hPositive k⟩) hVacant ambient hAmbient
  · change B.cells \ Z ⊆ ambient
    rwa [← he]
  · intro x hx y hy hAdj
    have hY : y ∈ O := he.symm ▸ hy.1
    rcases B.neighbour_mem_or_attachedFace axis (s axis) O hNested hLower hUpper hY hAdj with
      hIn | ⟨hFace, hEq⟩
    · exact hIn
    · exact False.elim (hTouch x y hY hFace hEq hAdj hx.1)

/-- At the entrance slice of a bent exit, only the original straight
link is present. The turn room and both later pieces lie strictly
beyond that plane along the original normal. -/
theorem StackedPhysicalExit.mem_outerLink_of_bentTrack_near
    {T minSpan extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} (E : StackedPhysicalExit T minSpan extra F f L s axis)
    (q : Site 3) (j : Fin 3) (hj : axis ≠ j) (hAlign : q axis = E.site axis)
    (hSpan : 0 < E.span) {y : Site 3} (hy : y ∈ E.bentTrackCells q j)
    (hNear : openCornerCoordinate (openCornerAnchor F s) s y axis = openCornerReach f L axis) :
    y ∈ E.outerLink.finsetCells := by
  let R := placedGridRoom T E.site
  have hFirst (h : R.lower axis ≤ y axis ∧ y axis < R.upper axis) : False := by
    change (placedGridRoom T E.site).lower axis ≤ y axis ∧ y axis < (placedGridRoom T E.site).upper axis at h
    have hP := E.profile.end_face
    have hPositive : (0 : ℤ) < E.span := Int.ofNat_lt.mpr hSpan
    cases hs : s axis <;>
      simp [openCornerCoordinate, openCornerGridExitLink, openCornerBox, hs] at hP hNear <;> omega
  simp only [StackedPhysicalExit.bentTrackCells, Finset.mem_union] at hy
  rcases hy with ((hLink | hRoom) | hBend) | hFar
  · exact hLink
  · exact False.elim (hFirst ((R.mem_finsetCells_iff y).mp hRoom axis))
  · have hB := ((placedGridBend T E.site q j (s j) false).mem_finsetCells_iff y).mp hBend axis
    have hR : R.lower axis ≤ y axis ∧ y axis < R.upper axis := by
      simpa [R, placedGridBend, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hB
    exact False.elim (hFirst hR)
  · have hR := ((placedGridRoom T q).mem_finsetCells_iff y).mp hFar axis
    exact False.elim (hFirst (by simpa [R, placedGridRoom, hAlign] using hR))

end ContinuousRectangleTilings

end

/-! A bent track ends at the literal native F/G cut, in either orientation. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton

private theorem nativeFace_mem (mode : OpenCornerExteriorMode) (a : Site 3) (s : Fin 3 → Bool)
    (f L : Fin 3 → ℕ) (hL : ∀ k, f k ≤ L k)
    (hf : ∀ k, 0 < f k) (axis : Fin 3) (hAxis : mode.hasExit axis)
    {u : Site 3} (hcut : openCornerCoordinate a s u axis = (openCornerReach f L axis : ℤ) - 1)
    (hWindow : ∀ j ≠ axis, 0 ≤ openCornerCoordinate a s u j ∧ openCornerCoordinate a s u j < (f j : ℤ)) :
    u ∈ mode.nativeObstacle a s f L := by
  have hF (h : axis = 0) : u ∈ (openCornerArenas a s f L).fArena.finsetCells := by
    subst axis
    have h1 := hWindow 1 (by decide)
    have h2 := hWindow 2 (by decide)
    have ha : (0 : ℤ) < L 0 := Int.ofNat_lt.mpr ((hf 0).trans_le (hL 0))
    simp [openCornerReach] at hcut
    simp [openCornerArenas, mem_openCornerRect]
    omega
  have hG (h : axis = 1) : u ∈ (openCornerArenas a s f L).gArm.finsetCells := by
    subst axis
    have h0 := hWindow 0 (by decide)
    have h2 := hWindow 2 (by decide)
    have ha : (0 : ℤ) < f 1 := Int.ofNat_lt.mpr (hf 1)
    simp [openCornerReach, Nat.cast_add] at hcut
    simp [openCornerArenas, mem_openCornerRect]
    omega
  have hGA (h : axis = 1) : u ∈ (openCornerArenas a s f L).gArena := by
    rw [← (openCornerArenas_partitions a s f L hL).gArena_split]
    exact Finset.mem_union_right _ (hG h)
  cases mode with
  | parked => exact (show False from hAxis).elim
  | ending => rw [OpenCornerExteriorMode.nativeObstacle_ending]; exact hF hAxis
  | startingParked =>
    rw [OpenCornerExteriorMode.nativeObstacle_startingParked a s f L hL]
    exact Finset.mem_union_right _ (hGA hAxis)
  | startAndEnd =>
    change u ∈ (OpenCornerExteriorMode.startAndEnd.nativeObstacle a s f L : Set (Site 3))
    rw [OpenCornerExteriorMode.nativeObstacle_both]
    rcases (show axis = 0 ∨ axis = 1 from hAxis) with he | he
    · exact Finset.mem_union_left _ (hF he)
    · exact Finset.mem_union_right _ (hGA he)

/-- The one exposed end of a native track is the exact original F/G
exit window. Every incident site beyond that end belongs to the
already removed native obstacle. -/
theorem StackedPhysicalExit.bentTrack_near_neighbor_mem_native
    {T minSpan extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} (E : StackedPhysicalExit T minSpan extra F f L s axis)
    (q : Site 3) (j : Fin 3) (hj : axis ≠ j) (hAlign : q axis = E.site axis) (hSpan : 0 < E.span)
    (mode : OpenCornerExteriorMode) (hAxis : mode.hasExit axis)
    (hL : ∀ k, f k ≤ L k) (hf : ∀ k, 0 < f k)
    (B : HalfOpenLatticeBox 3) (hFace : (if s axis then B.upper axis else B.lower axis) =
      physicalChartCut (openCornerAnchor F s) s axis (openCornerReach f L axis))
    {x y : Site 3} (hY : y ∈ E.bentTrackCells q j) (hyB : y ∈ B.cells)
    (hx : if s axis then x axis = B.upper axis else x axis + 1 = B.lower axis)
    (hEq : ∀ k ≠ axis, x k = y k) (hAdj : WireGridAdjacent x y) :
    x ∈ mode.nativeObstacle (openCornerAnchor F s) s f L := by
  let a := openCornerAnchor F s
  have hNormal : (x axis + 1 = y axis) ∨ (y axis + 1 = x axis) := by
    obtain ⟨k, hStep, _⟩ := hAdj
    have hk : k = axis := by
      by_contra hn
      have hh := hEq k hn
      rcases hStep with h | h <;> omega
    subst k
    exact hStep
  have hYcut : openCornerCoordinate a s y axis = (openCornerReach f L axis : ℤ) ∧
      openCornerCoordinate a s x axis = (openCornerReach f L axis : ℤ) - 1 := by
    have hB := hyB axis
    cases hs : s axis <;> simp [openCornerCoordinate, physicalChartCut, a, hs] at hFace hx ⊢ <;>
      rcases hNormal with h | h <;> omega
  obtain ⟨hy, hx⟩ := hYcut
  have hLink := E.mem_outerLink_of_bentTrack_near q j hj hAlign hSpan hY hy
  apply nativeFace_mem mode a s f L hL hf axis hAxis hx
  intro k hk
  have hv := (mem_openCornerBox _ _ _ _ _).mp hLink k
  have heq : openCornerCoordinate a s x k = openCornerCoordinate a s y k := by
    simp [openCornerCoordinate, hEq k hk]
  have hT : ((3 * T : ℕ) : ℤ) = 3 * (T : ℤ) := by push_cast; rfl
  have hq : (0 : ℤ) ≤ E.offset k := Int.natCast_nonneg _
  have hFit : (E.offset k : ℤ) + 3 * (T : ℤ) ≤ (f k : ℤ) := by exact_mod_cast E.transverse k hk
  rw [heq]
  simp only [if_neg hk, hT] at hv
  exact ⟨hq.trans hv.1, hv.2.trans_le hFit⟩

/-- For the actual native F/G obstacle the end-neighbor condition
follows from literal entrance alignment. -/
theorem StackedPhysicalExit.ambient_sdiff_attachedBentTrack_connected
    {T minSpan extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} (E : StackedPhysicalExit T minSpan extra F f L s axis)
    (q : Site 3) (j : Fin 3) (hJ : (2 : Fin 3) ≠ j) (hJA : j ≠ axis)
    (hAlign : ∀ k ≠ j, q k = E.site k) (hSpan : 0 < E.span) (hT : 0 < T)
    (mode : OpenCornerExteriorMode) (hAxis : mode.hasExit axis)
    (hL : ∀ k, f k ≤ L k) (hf : ∀ k, 0 < f k)
    (B : HalfOpenLatticeBox 3) (hPositive : ∀ k, B.lower k < B.upper k)
    (hFace : (if s axis then B.upper axis else B.lower axis) =
      physicalChartCut (openCornerAnchor F s) s axis (openCornerReach f L axis))
    (ambient : Set (Site 3)) (hAmbient : RegionPathConnected WireGridAdjacent ambient)
    (hMissing : Disjoint ambient (mode.nativeObstacle (openCornerAnchor F s) s f L : Set (Site 3))) :
    let O := (E.bentTrackCells q j : Set (Site 3))
    O ⊆ B.cells →
    B.lower 2 < (placedGridRoom T E.site).lower 2 →
    (placedGridRoom T E.site).upper 2 < B.upper 2 →
    (∀ y ∈ O, ∀ k, (k ≠ axis ∨ s axis = true) → B.lower k < y k) →
    (∀ y ∈ O, ∀ k, (k ≠ axis ∨ s axis = false) → y k + 1 < B.upper k) →
    (B.cells \ O ⊆ ambient) →
    RegionPathConnected WireGridAdjacent (ambient \ O) := by
  intro O hNested hLo hHi hLower hUpper hCollar
  have hA : (2 : Fin 3) ≠ axis := (OpenCornerExteriorMode.hasExit_ne_vertical hAxis).symm
  apply E.ambient_sdiff_bentTrack_connected q j hJ hA hJA (hAlign 2 hJ) hT B hPositive ambient hAmbient
    hNested hLo hHi hLower hUpper hCollar
  intro x y hy hx hEq hAdj hxA
  apply Set.disjoint_left.mp hMissing hxA
  exact E.bentTrack_near_neighbor_mem_native q j hJA.symm (hAlign axis hJA.symm) hSpan
    mode hAxis hL hf B hFace hy (hNested hy) hx hEq hAdj

end ContinuousRectangleTilings

end

/-! Exact rectangular envelopes for the literal staggered exit tracks. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton



/-- The literal entrance plane separates a track envelope from the
entire original mixed node, including the parked part. -/
theorem bentTrackEnvelope_disjoint_native
    (mode : OpenCornerExteriorMode) (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (hL : ∀ j, f j ≤ L j) (axis : Fin 3) (B : HalfOpenLatticeBox 3)
    (hFace : (if s axis then B.upper axis else B.lower axis) =
      physicalChartCut a s axis (openCornerReach f L axis)) :
    Disjoint B.cells (mode.nativeObstacle a s f L : Set (Site 3)) := by
  apply Set.disjoint_left.mpr
  intro x hx hn
  obtain ⟨_, hF, hG⟩ := openCornerArenas_hull_cover a s f L hL
  have h := mode.nativeObstacle_subset_full a s f L hL hn
  have hm : x ∈ (openCornerHull a s (openCornerReach f L)).finsetCells :=
    (Finset.mem_union.mp h).elim (fun hy => hF hy) (fun hy => hG hy)
  have hi := (mem_openCornerBox a s 0 (fun j => (openCornerReach f L j : ℤ)) x).mp hm axis
  have hxA := hx axis
  cases hs : s axis <;> simp [openCornerCoordinate, physicalChartCut, hs] at hi hFace <;> omega





end ContinuousRectangleTilings

end

/-! A rectangular projected wrapper for the two free-x collar extensions. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings.StartingColumnCollar

variable (C : StartingColumnCollar)







/-- The enlarged exceptional Q obstacle is still a down-set. Taking
the common rectangular wrapper avoids unsupported claims about the
complement of two independent thin projections. -/
theorem freeWrapper_obstacle_downSet
    (hL : ∀ j, C.footprintWidth j ≤ C.carrierWidth j)
    (hY : C.footprintWidth 1 + C.collarWidth 0 ≤ C.carrierWidth 1)
    (hZ : C.footprintWidth 2 + C.collarWidth 1 ≤ C.carrierWidth 2) :
    let old := OpenCornerExteriorMode.startingParked.nativeObstacle C.anchor C.reflected C.footprintWidth C.carrierWidth
    OpenCornerDownSet C.anchor C.reflected ((old ∪ C.freeWrapper.finsetCells : Finset (Site 3)) : Set (Site 3)) := by
  intro old
  let wing := openCornerRect C.anchor C.reflected 0 (C.footprintWidth 0 + C.extensionWidth 0 : ℕ)
    0 (C.footprintWidth 1 + C.collarWidth 0 : ℕ) 0 (C.footprintWidth 2 + C.collarWidth 1 : ℕ)
  have hOld : OpenCornerDownSet C.anchor C.reflected (old : Set (Site 3)) :=
    OpenCornerExteriorMode.startingParked.nativeObstacle_downSet C.anchor C.reflected _ _ hL
  have hWing : OpenCornerDownSet C.anchor C.reflected (wing.finsetCells : Set (Site 3)) := by
    intro u v hu hv hle
    change u ∈ wing.finsetCells at hu
    change v ∈ wing.finsetCells
    rw [mem_openCornerRect] at hu ⊢
    exact ⟨⟨hv 0, (hle 0).trans_lt hu.1.2⟩, ⟨hv 1, (hle 1).trans_lt hu.2.1.2⟩,
      ⟨hv 2, (hle 2).trans_lt hu.2.2.2⟩⟩
  have hEq : old ∪ C.freeWrapper.finsetCells = old ∪ wing.finsetCells := by
    have hOriginal : old = C.original.footprint.finsetCells ∪ C.original.gArena :=
      OpenCornerExteriorMode.nativeObstacle_startingParked C.anchor C.reflected _ _ hL
    have hy := Int.ofNat_le.mpr hY
    have hz := Int.ofNat_le.mpr hZ
    ext u
    rw [hOriginal]
    simp [original, OpenCornerArenas.gArena, openCornerArenas, freeWrapper, wing, mem_openCornerRect, Nat.cast_add]
    omega
  rw [hEq, Finset.coe_union]
  intro u v hu hv hle
  rcases hu with hu | hu
  · exact Or.inl (hOld hu hv hle)
  · exact Or.inr (hWing hu hv hle)



end ContinuousRectangleTilings.StartingColumnCollar

end

/-! Exterior connectivity with the rectangular starting-column collar wrapper. -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- The starting mixed node and its free-x collar wrapper still admit
the actual G bent detour. The wrapper ends before the unchanged G
entry plane, in every orientation. -/
theorem FixedApertureBentExit.startingWrapperExterior_connected_p2mProof_96073177c1d1
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (w u : Fin 2 → ℕ) (lo hi : Site 3) (hT : 0 < T) (hSpan : 0 < X.native.span)
    (hL : ∀ j, f j ≤ L j) (hf : ∀ j, 0 < f j) (hLo : ∀ j, lo j ≤ 0)
    (hHi : ∀ j, (openCornerReach f L j : ℤ) + 1 ≤ hi j)
    (hY : f 1 + w 0 ≤ L 1) (hZ : f 2 + w 1 ≤ L 2)
    (hW : ∀ j, ((![f 0 + u 0, f 1 + w 0, f 2 + w 1] : Fin 3 → ℕ) j : ℤ) + 1 ≤ hi j) :
    let a := openCornerAnchor F s
    let C : StartingColumnCollar := ⟨a, s, f, L, w, u⟩
    let A := openCornerBox a s lo hi
    (∀ k, A.lower k + 1 ≤ (placedGridRoom T X.native.site).lower k ∧
      (placedGridRoom T X.native.site).upper k + 1 ≤ A.upper k) →
    (∀ k, A.lower k + 1 ≤ (placedGridRoom T X.far).lower k ∧
      (placedGridRoom T X.far).upper k + 1 ≤ A.upper k) →
    RegionPathConnected WireGridAdjacent
      (A.cells \ ((OpenCornerExteriorMode.startingParked.nativeObstacle a s f L : Set (Site 3)) ∪
        ((C.freeWrapper.finsetCells : Set (Site 3)) ∪
          (X.native.bentTrackCells X.far 0 : Set (Site 3))))) := by
  intro a C A hNative hFar
  let mode := OpenCornerExteriorMode.startingParked
  let N := (mode.nativeObstacle a s f L : Set (Site 3))
  let W := (C.freeWrapper.finsetCells : Set (Site 3))
  let O := (X.native.bentTrackCells X.far 0 : Set (Site 3))
  have hNatW (x : Site 3) (hx : x ∈ W) : ∀ j, 0 ≤ openCornerCoordinate a s x j ∧
      openCornerCoordinate a s x j <
        ((![f 0 + u 0, f 1 + w 0, f 2 + w 1] : Fin 3 → ℕ) j : ℤ) := by
    change x ∈ C.freeWrapper.finsetCells at hx
    simp only [C, StartingColumnCollar.freeWrapper, mem_openCornerRect] at hx
    intro j
    fin_cases j
    · exact ⟨(Int.natCast_nonneg _).trans hx.1.1, hx.1.2⟩
    · exact hx.2.1
    · exact hx.2.2
  have hDown : OpenCornerDownSet a s (N ∪ W) := by
    simpa only [Finset.coe_union, C, N, W, mode] using C.freeWrapper_obstacle_downSet hL hY hZ
  have hBound (x : Site 3) (hx : x ∈ N ∪ W) (j : Fin 3) :
      0 ≤ openCornerCoordinate a s x j ∧ openCornerCoordinate a s x j < hi j - 1 := by
    rcases hx with hx | hx
    · obtain ⟨_, hF, hG⟩ := openCornerArenas_hull_cover a s f L hL
      have hu := mode.nativeObstacle_subset_full a s f L hL hx
      have hm : x ∈ (openCornerHull a s (openCornerReach f L)).finsetCells :=
        (Finset.mem_union.mp hu).elim (fun h => hF h) (fun h => hG h)
      have hb := (mem_openCornerBox a s 0 (fun j => (openCornerReach f L j : ℤ)) x).mp hm j
      have hh := hHi j
      exact ⟨hb.1, by omega⟩
    · have hb := hNatW x hx j
      have hh := hW j
      exact ⟨hb.1, by omega⟩
  have hAmbient : RegionPathConnected WireGridAdjacent (A.cells \ (N ∪ W)) := by
    exact hDown.complement_connected_with_entry_margins a s lo hi hLo
      (fun j => (show (0 : ℤ) < (openCornerReach f L j : ℤ) + 1 by omega).trans_le (hHi j)) hBound
  have hTurn : openCornerTurnAxis (1 : Fin 3) = 0 := by decide
  have hSame (k : Fin 3) (hk : k ≠ 0) : X.far k = X.native.site k := X.same k (by rwa [hTurn])
  obtain ⟨B, hPos, hPlane, hLow, hHigh, hO, hNear, hAway, hInside⟩ :=
    X.native.exists_bentTrack_detourEnvelope X.far 0 (by decide) (by decide) (by decide) hSame hT
  have hCut : (lo 1 : ℤ) ≤ openCornerReach f L 1 ∧ (openCornerReach f L 1 : ℤ) ≤ hi 1 := by
    exact ⟨(hLo 1).trans (Int.natCast_nonneg _), by have hh := hHi 1; omega⟩
  have hIn : B.cells ⊆ A.cells := hInside A hNative hFar (by
    have hc := hCut
    cases hs : s 1 <;> simp [A, a, openCornerBox, physicalChartCut, hs] <;> omega) (by
    have hc := hCut
    cases hs : s 1 <;> simp [A, a, openCornerBox, physicalChartCut, hs] <;> omega)
  have hOld : Disjoint B.cells N := bentTrackEnvelope_disjoint_native mode a s f L hL 1 B hPlane
  have hNew : Disjoint B.cells W := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hx1 := hx 1
    have hy1 := (hNatW x hy 1).2
    have hY' := Int.ofNat_le.mpr hY
    have hf' := Int.natCast_nonneg (f 1)
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_add] at hy1
    cases hs : s 1 <;> simp [a, physicalChartCut, openCornerReach, openCornerCoordinate, hs, Nat.cast_add] at hPlane hy1 <;> omega
  have hConn : RegionPathConnected WireGridAdjacent ((A.cells \ (N ∪ W)) \ O) := by
    exact X.native.ambient_sdiff_attachedBentTrack_connected X.far 0 (by decide) (by decide) hSame
      hSpan hT mode (by simp [mode, OpenCornerExteriorMode.hasExit]) hL hf B hPos hPlane _ hAmbient
      (Set.disjoint_left.mpr fun _ hx hn => hx.2 (Or.inl hn)) hO
      (by omega) (by omega) hNear hAway
      (fun _ hx => ⟨hIn hx.1, fun h => h.elim
        (Set.disjoint_left.mp hOld hx.1) (Set.disjoint_left.mp hNew hx.1)⟩)
  have hEq : (A.cells \ (N ∪ W)) \ O = A.cells \ (N ∪ (W ∪ O)) := by
    ext x
    simp only [Set.mem_diff, Set.mem_union]
    tauto
  exact hEq ▸ hConn

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.FixedApertureBentExit.startingWrapperExterior_connected_p2mProof_96073177c1d1 := @ContinuousRectangleTilings.FixedApertureBentExit.startingWrapperExterior_connected_p2mProof_96073177c1d1
