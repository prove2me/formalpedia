-- Prove2me | solution 1 for ContinuousRectangleTilings.nativeLanding_restored_eq_sdiff
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:03:53.95227+00:00
-- url     : https://prove2.me/submissions/de56712a-7420-4063-bb52-14847f917e11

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_19.hex_18.Def_RectangleTilingsNativeArmCore
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_e9.hex_e2.Def_RectangleTilingsNativeTrackGridChart
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_62.hex_c0.Def_RectangleTilingsNetworkOpenCornerExterior
import Definitions.hex_31.hex_79.Def_RectangleTilingsNativeLandingRooms
import Definitions.hex_8e.hex_c5.Def_RectangleTilingsNativeCoreDelivery
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Theorems.hex_a8.hex_bf.Thm_ContinuousRectangleTilings_StackedPhysicalExit_exists_bentTrack_detourEnvelope
import Theorems.hex_2d.hex_81.Thm_ContinuousRectangleTilings_OpenCornerExteriorMode_nativeObstacle_eq_terminals_union_arms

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

/-! Jointly select private far columns after fixed-width native F/G exits. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton





theorem openCornerTurnAxis_ne_vertical (i : Fin 3) : openCornerTurnAxis i ≠ 2 := by
  fin_cases i <;> decide









namespace FixedApertureBentExit

variable {I : Type*} [Fintype I] {banned : Fin 3 → Finset ℤ}
  {T fat minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
  {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
  (X : FixedApertureBentExit I banned T fat minSpan turnMargin extra F f L s axis cut)





end FixedApertureBentExit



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

/-! The exact finite grid of an exceptional native node and its staggered tracks. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton











theorem nativeBentChart_remove_exact {I : Type} [Fintype I] {T minSpan extra : ℕ}
    (mode : OpenCornerExteriorMode) (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3)
    (E : ∀ t, StackedPhysicalExit T minSpan extra F f L s (axis t)) (far : I → Site 3)
    (A : HalfOpenLatticeBox 3) :
    (cohortCommonExterior A Finset.univ (nativeBentChartBoxes mode F f L s axis E far) : Set (Site 3)) =
      A.cells \ ((mode.nativeObstacle (openCornerAnchor F s) s f L : Set (Site 3)) ∪
        {x | ∃ t, x ∈ (E t).bentTrackCells (far t) (openCornerTurnAxis (axis t))}) := by
  classical
  ext x
  simp only [cohortCommonExterior, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ,
    true_and, HalfOpenLatticeBox.mem_finsetCells_iff, Set.mem_diff, Set.mem_union, Set.mem_setOf_eq]
  apply and_congr_right
  intro _
  apply not_congr
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | inl v =>
      exact Or.inl (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _,
        ((mode.obstacleBoxes (openCornerAnchor F s) s f L v).mem_finsetCells_iff x).mpr hp⟩)
    | inr p =>
      refine Or.inr ⟨p.1, ?_⟩
      rw [← (E p.1).trackBox_cover]
      exact Finset.mem_biUnion.mpr ⟨p.2, Finset.mem_univ _,
        ((E p.1).trackBox (far p.1) (openCornerTurnAxis (axis p.1)) p.2 |>.mem_finsetCells_iff x).mpr hp⟩
  · rintro (hn | ⟨t, ht⟩)
    · obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hn
      exact ⟨Sum.inl v, ((mode.obstacleBoxes (openCornerAnchor F s) s f L v).mem_finsetCells_iff x).mp hv⟩
    · rw [← (E t).trackBox_cover] at ht
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp ht
      exact ⟨Sum.inr (t, v), ((E t).trackBox (far t) (openCornerTurnAxis (axis t)) v |>.mem_finsetCells_iff x).mp hv⟩





end ContinuousRectangleTilings

end

/-! The actual periodic core inside each native F or G arm. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace ContinuousRectangleTilings



theorem nativeExitArm_zero (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) :
    nativeExitArm a s f L 0 = (openCornerArenas a s f L).fArm := by
  apply HalfOpenLatticeBox.ext
  all_goals
    funext j
    fin_cases j <;> simp [nativeExitArm, openCornerArenas, openCornerRect, openCornerReach, openCornerBox]

theorem nativeExitArm_one (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) :
    nativeExitArm a s f L 1 = (openCornerArenas a s f L).gArm := by
  apply HalfOpenLatticeBox.ext
  all_goals
    funext j
    fin_cases j <;> simp [nativeExitArm, openCornerArenas, openCornerRect, openCornerReach, openCornerBox]











end ContinuousRectangleTilings

end

/-! Literal terminals and returned sleeves in the native F/G arena. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings

open OpenCornerExteriorMode





/-- Disjointness of the actual F and G arms is inherited from their
literal open-corner arenas. -/
theorem nativeExitArms_disjoint (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (hL : ∀ j, f j ≤ L j) {i j : Fin 3} (hi : i ≠ 2) (hj : j ≠ 2) (hne : i ≠ j) :
    Disjoint (nativeExitArm a s f L i).finsetCells (nativeExitArm a s f L j).finsetCells := by
  let A := openCornerArenas a s f L
  have p := openCornerArenas_partitions a s f L hL
  have hF : A.fArm.finsetCells ⊆ A.fArena.finsetCells := p.fArena_split ▸ Finset.subset_union_right
  have hG : A.gArm.finsetCells ⊆ A.gArena := p.gArena_split ▸ Finset.subset_union_right
  have h := p.arenas_disjoint.mono hF hG
  have hKind (k : Fin 3) (hk : k ≠ 2) : k = 0 ∨ k = 1 := by fin_cases k <;> simp_all
  rcases hKind i hi with rfl | rfl <;> rcases hKind j hj with rfl | rfl
  · exact (hne rfl).elim
  · rw [nativeExitArm_zero, nativeExitArm_one]
    exact h
  · rw [nativeExitArm_zero, nativeExitArm_one]
    exact h.symm
  · exact (hne rfl).elim

/-- Restoring the lateral sleeves leaves exactly the literal port
terminals and periodic arm cores, together with the other reserved
pieces of the native delivery. -/
theorem nativeArms_restoreExterior_exact {d : ℕ} {I : Type*}
    (ambient terminals extra : Finset (Site d)) (S : Finset I) (arm core : I → Finset (Site d))
    (hOwn : ∀ t ∈ S, arm t ⊆ ambient \ (terminals ∪ extra))
    (hCore : ∀ t ∈ S, core t ⊆ arm t)
    (hPair : (S : Set I).PairwiseDisjoint arm) :
    let exterior := ambient \ ((terminals ∪ extra) ∪ S.biUnion arm)
    let sleeves := S.biUnion fun t => arm t \ core t
    Disjoint exterior sleeves ∧
    exterior ∪ sleeves = ambient \ ((terminals ∪ extra) ∪ S.biUnion core) := by
  intro exterior sleeves
  constructor
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨t, ht, h⟩ := Finset.mem_biUnion.mp hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨t, ht, (Finset.mem_sdiff.mp h).1⟩))
  · ext x
    simp only [exterior, sleeves, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion]
    constructor
    · rintro (⟨hx, hNo⟩ | ⟨t, ht, hArm, hNo⟩)
      · refine ⟨hx, ?_⟩
        rintro (h | ⟨t, ht, hc⟩)
        · exact hNo (Or.inl h)
        · exact hNo (Or.inr ⟨t, ht, hCore t ht hc⟩)
      · have hh := Finset.mem_sdiff.mp (hOwn t ht hArm)
        refine ⟨hh.1, ?_⟩
        rintro (h | ⟨u, hu, hc⟩)
        · exact hh.2 (Finset.mem_union.mpr h)
        · by_cases he : u = t
          · exact hNo (he ▸ hc)
          · exact Finset.disjoint_left.mp (hPair ht hu (Ne.symm he)) hArm (hCore u hu hc)
    · rintro ⟨hx, hNo⟩
      by_cases h : ∃ t ∈ S, x ∈ arm t
      · obtain ⟨t, ht, ha⟩ := h
        exact Or.inr ⟨t, ht, ha, fun hc => hNo (Or.inr ⟨t, ht, hc⟩)⟩
      · exact Or.inl ⟨hx, fun hh => hh.elim (fun h => hNo (Or.inl h)) h⟩

end ContinuousRectangleTilings

end

/-! Exact exterior chart of widened native handoffs. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton



theorem nativeLandingChart_remove_exact {I : Type} [Fintype I] {T minSpan extra : ℕ}
    (mode : OpenCornerExteriorMode) (F A : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ) (s : Fin 3 → Bool)
    (axis : I → Fin 3) (E : ∀ t, StackedPhysicalExit T minSpan extra F f L s (axis t))
    (far : I → Site 3) (wing : ℕ) (cut : ℤ) :
    let before := nativeBeforeLanding A (s 2) cut
    let old := (cohortCommonExterior A Finset.univ (nativeBentChartBoxes mode F f L s axis E far) : Set (Site 3))
    (cohortCommonExterior A Finset.univ (nativeLandingChartBoxes mode F A f L s axis E far wing cut) : Set (Site 3)) =
      old \ {x | ∃ t, x ∈ (nativeLandingRoom A T wing (far t) (s 2) cut).cells ∨
        x ∈ (nativeDeliveryColumn before T (far t) (s 2)).cells} := by
  classical
  intro before old
  ext x
  simp only [old, cohortCommonExterior, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ,
    true_and, HalfOpenLatticeBox.mem_finsetCells_iff, Set.mem_diff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨⟨hx, fun ⟨t, ht⟩ => h ⟨Sum.inl t, ht⟩⟩, ?_⟩
    rintro ⟨t, ht | ht⟩
    · exact h ⟨Sum.inr (t, true), ht⟩
    · exact h ⟨Sum.inr (t, false), ht⟩
  · rintro ⟨⟨hx, h₁⟩, h₂⟩
    refine ⟨hx, ?_⟩
    rintro ⟨t, ht⟩
    cases t with
    | inl t => exact h₁ ⟨t, ht⟩
    | inr t =>
      rcases t with ⟨t, b⟩
      cases b
      · exact h₂ ⟨t, Or.inr ht⟩
      · exact h₂ ⟨t, Or.inl ht⟩









end ContinuousRectangleTilings

end

/-! Literal complement left by the complete native path and terminals. -/
set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem nativeExitArm_disjoint_terminals (mode : OpenCornerExteriorMode)
    (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) (hL : ∀ j, f j ≤ L j)
    (axis : Fin 3) (hAxis : axis ≠ 2) :
    Disjoint (nativeExitArm a s f L axis).finsetCells (mode.nativeTerminals a s f L) := by
  let A := openCornerArenas a s f L
  have p := openCornerArenas_partitions a s f L hL
  have hKind : axis = 0 ∨ axis = 1 := by fin_cases axis <;> simp_all
  have hFoot : A.footprint.finsetCells ⊆ A.fArena.finsetCells := p.fArena_split ▸ Finset.subset_union_left
  have hF : A.fArm.finsetCells ⊆ A.fArena.finsetCells := p.fArena_split ▸ Finset.subset_union_right
  have hG : A.gArm.finsetCells ⊆ A.gArena := p.gArena_split ▸ Finset.subset_union_right
  have hGT : A.gTerminal ⊆ A.gArena := p.gArena_split ▸ Finset.subset_union_left
  have hTerm : mode.nativeTerminals a s f L ⊆ A.footprint.finsetCells ∪ A.gTerminal := by
    cases mode <;> first | exact Finset.subset_union_left | exact Finset.Subset.refl _
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hY := Finset.mem_union.mp (hTerm hy)
  rcases hKind with h | h
  · rw [h, nativeExitArm_zero] at hx
    exact hY.elim (fun hy => Finset.disjoint_left.mp p.fSplit_disjoint hy hx)
      (fun hy => Finset.disjoint_left.mp p.arenas_disjoint (hF hx) (hGT hy))
  · rw [h, nativeExitArm_one] at hx
    exact hY.elim (fun hy => Finset.disjoint_left.mp p.arenas_disjoint (hFoot hy) (hG hx))
      (fun hy => Finset.disjoint_left.mp p.gSplit_disjoint hy hx)

/-- The projected region filled at the native outlet is exactly the
enclosure minus the literal terminals and the prescribed complete cores. -/
theorem nativeLanding_restored_eq_sdiff_p2mProof_5329e3489baf {I J : Type} [Fintype I] [Fintype J]
    (banned : Fin 3 → Finset ℤ) {T pad minSpan turnMargin extra : ℕ}
    (mode : OpenCornerExteriorMode) (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (lo hi : Site 3) (wing : ℕ) (z : ℤ) (fat : ℕ)
    (hTpos : 0 < T) (hT : fat ≤ T) (hPad : fat ≤ pad)
    (hf : fat ≤ f 1) (hfL : f 0 + fat ≤ L 0) (hL : ∀ j, f j ≤ L j)
    (hLo : ∀ j, lo j ≤ 0) (hHi : ∀ j, (openCornerReach f L j : ℤ) ≤ hi j) (hz : (f 2 : ℤ) ≤ z)
    (hAxis : Function.Injective axis) (hTag : ∀ j, mode.hasExit j ↔ ∃ t, axis t = j) :
    let a := openCornerAnchor F s
    let R := openCornerBox a s lo hi
    let p := physicalChartCut a s 2 z
    let before := nativeBeforeLanding R (s 2) p
    let arm (t : I) := (nativeExitArm a s f L (axis t)).finsetCells
    let core (t : I) := (X t).native.literalArmCore.finsetCells
    let boxes := nativeLandingChartBoxes mode F R f L s axis (fun t => (X t).native) (fun t => (X t).far) wing p
    let U := cohortCommonExterior R Finset.univ boxes
    (∀ t, Disjoint (nativeDeliveryCollar before T (X t).far (s 2)).cells
      (mode.nativeObstacle a s f L : Set (Site 3))) →
    U ∪ Finset.univ.biUnion (fun t => arm t \ core t) =
      R.finsetCells \ (mode.nativeTerminals a s f L ∪ Finset.univ.biUnion (fun t => (X t).nativePathCore R wing p)) := by
  classical
  intro a R p before arm core boxes U hSafe
  let track (t : I) := (X t).native.bentTrackCells (X t).far (openCornerTurnAxis (axis t))
  let U2 (t : I) := (nativeDeliveryColumn before T (X t).far (s 2)).finsetCells
  let V (t : I) := (nativeLandingRoom R T wing (X t).far (s 2) p).finsetCells
  let extraCells := Finset.univ.biUnion fun t => (track t ∪ U2 t) ∪ V t
  let terminals := mode.nativeTerminals a s f L
  have hAxis' (t : I) : axis t ≠ 2 :=
    OpenCornerExteriorMode.hasExit_ne_vertical ((hTag _).mpr ⟨t, rfl⟩)
  have hMode := mode.nativeObstacle_eq_terminals_union_arms a s f L hL axis hTag
  have hIn (t : I) (x : Site 3) (hx : x ∈ arm t) : x ∈ mode.nativeObstacle a s f L := by
    rw [hMode]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hx⟩)
  have hRc (j : Fin 3) : f j ≤ openCornerReach f L j := by
    fin_cases j
    · exact hL 0
    · simp [openCornerReach]
    · exact hL 2
  have hOrient (t : I) {x : Site 3} (hx : x ∈ arm t) :
      ∀ j, 0 ≤ openCornerCoordinate a s x j ∧
        openCornerCoordinate a s x j < openCornerReach f L j := by
    change x ∈ (nativeExitArm a s f L (axis t)).finsetCells at hx
    rw [nativeExitArm, mem_openCornerBox] at hx
    intro j
    obtain ⟨hl, hu⟩ := hx j
    by_cases h : j = axis t
    · simp only [if_pos h] at hl hu
      constructor
      · by_cases h0 : axis t = 0
        · simp only [if_pos h0] at hl
          exact (Int.natCast_nonneg _).trans hl
        · simp only [if_neg h0] at hl
          exact (Int.natCast_nonneg _).trans hl
      · simpa only [← h] using hu
    · simp only [if_neg h] at hl hu
      exact ⟨hl, hu.trans_le (Int.ofNat_le.mpr (hRc j))⟩
  have hTrack (u : I) : Disjoint (track u : Set (Site 3)) (mode.nativeObstacle a s f L : Set (Site 3)) := by
    obtain ⟨B, _, hFace, _, _, hNest, _, _, _⟩ :=
      (X u).native.exists_bentTrack_detourEnvelope (X u).far (openCornerTurnAxis (axis u))
        (openCornerTurnAxis_ne_vertical _).symm (hAxis' u).symm (openCornerTurnAxis_ne _)
        (X u).same hTpos
    exact (bentTrackEnvelope_disjoint_native mode a s f L hL (axis u) B hFace).mono_left hNest
  have hU2 (u : I) : (U2 u : Set (Site 3)) ⊆ (nativeDeliveryCollar before T (X u).far (s 2)).cells := by
    intro x hx j
    have h := ((nativeDeliveryColumn before T (X u).far (s 2)).mem_finsetCells_iff x).mp hx j
    by_cases hj : j = 2
    · subst j
      simpa [nativeDeliveryColumn, nativeDeliveryCollar, HalfOpenLatticeBox.axisSlab] using h
    · have hT' := Int.natCast_nonneg T
      simp only [nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridCore] at h
      simp only [nativeDeliveryCollar, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridRoom]
      omega
  have hArmV (t u : I) : Disjoint (arm t) (V u) := by
    apply Finset.disjoint_left.mpr
    intro x hx hv
    have ht : openCornerCoordinate a s x 2 < f 2 := by
      change x ∈ (nativeExitArm a s f L (axis t)).finsetCells at hx
      rw [nativeExitArm, mem_openCornerBox] at hx
      simpa only [if_neg (hAxis' t).symm] using (hx 2).2
    have h := ((nativeLandingRoom R T wing (X u).far (s 2) p).mem_finsetCells_iff x).mp hv 2
    cases hs : s 2 <;>
      simp [nativeLandingRoom, HalfOpenLatticeBox.axisSlab, p, physicalChartCut, openCornerCoordinate, hs] at h ht <;>
      omega
  have hOwn (t : I) (_ht : t ∈ (Finset.univ : Finset I)) : arm t ⊆ R.finsetCells \ (terminals ∪ extraCells) := by
    intro x hx
    apply Finset.mem_sdiff.mpr
    constructor
    · rw [mem_openCornerBox]
      exact fun j => ⟨(hLo j).trans ((hOrient t hx j).1),
        ((hOrient t hx j).2).trans_le (hHi j)⟩
    · intro h
      rcases Finset.mem_union.mp h with h | h
      · exact Finset.disjoint_left.mp (nativeExitArm_disjoint_terminals mode a s f L hL (axis t) (hAxis' t)) hx h
      · obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp h
        rcases Finset.mem_union.mp hu with hu | hu
        · rcases Finset.mem_union.mp hu with hu | hu
          · exact Set.disjoint_left.mp (hTrack u) hu (hIn t x hx)
          · exact Set.disjoint_left.mp (hSafe u) (hU2 u hu) (hIn t x hx)
        · exact Finset.disjoint_left.mp (hArmV t u) hx hu
  have hCore (t : I) (_ht : t ∈ (Finset.univ : Finset I)) : core t ⊆ arm t :=
    (((X t).literalArmShell fat (hAxis' t) hT hPad hf hfL).nested
      (Int.natCast_nonneg fat)).finsetCells_subset
  have hPair : ((Finset.univ : Finset I) : Set I).PairwiseDisjoint arm :=
    fun t _ u _ htu => nativeExitArms_disjoint a s f L hL (hAxis' t) (hAxis' u) (hAxis.ne htu)
  have hRemove : U = R.finsetCells \ ((terminals ∪ extraCells) ∪ Finset.univ.biUnion arm) := by
    apply Finset.coe_injective
    rw [show (U : Set (Site 3)) = _ from nativeLandingChart_remove_exact mode F R f L s axis
      (fun t => (X t).native) (fun t => (X t).far) wing p, nativeBentChart_remove_exact, hMode]
    ext x
    simp only [extraCells, Finset.coe_sdiff, Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Set.mem_diff, Set.mem_union, Set.mem_setOf_eq, HalfOpenLatticeBox.mem_finsetCells_iff]
    simp only [terminals, track, U2, V, arm, HalfOpenLatticeBox.mem_finsetCells_iff]
    constructor
    · rintro ⟨⟨hx, hN⟩, hNo⟩
      refine ⟨hx, ?_⟩
      rintro ((ht | ⟨t, (ht | ht) | ht⟩) | ha)
      · exact hN (Or.inl (Or.inl ht))
      · exact hN (Or.inr ⟨t, ht⟩)
      · exact hNo ⟨t, Or.inr ht⟩
      · exact hNo ⟨t, Or.inl ht⟩
      · exact hN (Or.inl (Or.inr ha))
    · rintro ⟨hx, hNo⟩
      refine ⟨⟨hx, ?_⟩, ?_⟩
      · rintro ((ht | ha) | ⟨t, ht⟩)
        · exact hNo (Or.inl (Or.inl ht))
        · exact hNo (Or.inr ha)
        · exact hNo (Or.inl (Or.inr ⟨t, Or.inl (Or.inl ht)⟩))
      · rintro ⟨t, ht | ht⟩
        · exact hNo (Or.inl (Or.inr ⟨t, Or.inr ht⟩))
        · exact hNo (Or.inl (Or.inr ⟨t, Or.inl (Or.inr ht)⟩))
  rw [hRemove, (nativeArms_restoreExterior_exact R.finsetCells terminals extraCells Finset.univ arm core
    hOwn hCore hPair).2]
  congr 1
  ext x
  simp only [extraCells, terminals, core, FixedApertureBentExit.nativePathCore,
    track, U2, V, before, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ((ht | ⟨t, (h | h) | h⟩) | ⟨t, h⟩)
    · exact Or.inl ht
    · exact Or.inr ⟨t, Or.inl (Or.inl (Or.inr h))⟩
    · exact Or.inr ⟨t, Or.inl (Or.inr h)⟩
    · exact Or.inr ⟨t, Or.inr h⟩
    · exact Or.inr ⟨t, Or.inl (Or.inl (Or.inl h))⟩
  · rintro (ht | ⟨t, ((h | h) | h) | h⟩)
    · exact Or.inl (Or.inl ht)
    · exact Or.inr ⟨t, h⟩
    · exact Or.inl (Or.inr ⟨t, Or.inl (Or.inl h)⟩)
    · exact Or.inl (Or.inr ⟨t, Or.inl (Or.inr h)⟩)
    · exact Or.inl (Or.inr ⟨t, Or.inr h⟩)

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.nativeLanding_restored_eq_sdiff_p2mProof_5329e3489baf := @ContinuousRectangleTilings.nativeLanding_restored_eq_sdiff_p2mProof_5329e3489baf
