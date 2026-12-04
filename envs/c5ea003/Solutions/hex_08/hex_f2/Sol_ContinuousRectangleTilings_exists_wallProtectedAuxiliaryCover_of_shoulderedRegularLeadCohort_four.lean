-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_wallProtectedAuxiliaryCover_of_shoulderedRegularLeadCohort_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T11:01:32.06569+00:00
-- url     : https://prove2.me/submissions/56b97931-9472-4313-9f2e-6baf28e8588b

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_3b.hex_82.Def_RectangleTilingsNetworkTree
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_6d.hex_ab.Def_RectangleTilingsEndpointNetworkExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_ab.hex_cc.Def_RectangleTilingsCohortCutGeometry
import Definitions.hex_83.hex_c9.Def_RectangleTilingsNativeAtlasWallEligibility
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_85.hex_da.Def_RectangleTilingsWideNativeLeadTube
import Definitions.hex_d5.hex_5e.Def_RectangleTilingsAuxiliaryCutAtlasCover
import Definitions.hex_17.hex_5d.Def_RectangleTilingsCompressedCutFamilies
import Definitions.hex_e1.hex_62.Def_RectangleTilingsCompressedNativeInput
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_f3.hex_35.Def_RectangleTilingsProjectedWindowOutlet
import Definitions.hex_8d.hex_c4.Def_RectangleTilingsNativePathChart
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_9e.hex_a9.Def_RectangleTilingsCohortStretchCover
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_b2.hex_ea.Def_RectangleTilingsWallReserveCharts
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_72.hex_15.Def_RectangleTilingsDiagonalFootprintPlacement
import Definitions.hex_53.hex_2f.Def_RectangleTilingsCapRoomStretch
import Definitions.hex_6b.hex_e5.Def_RectangleTilingsCapRoomTemplate
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_9f.hex_f9.Def_RectangleTilingsPhysicalCohortConverter
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_70.hex_f5.Def_RectangleTilingsEarlyWallReserveCompression
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_cc.hex_47.Def_RectangleTilingsPeriodicSourceWallSplit
import Definitions.hex_ba.hex_fd.Def_RectangleTilingsLocalCohortOutlet
import Definitions.hex_ea.hex_e3.Def_RectangleTilingsCohortUpperInputChart
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Theorems.hex_c9.hex_7b.Thm_ContinuousRectangleTilings_ExteriorFatChart_attach_preserving
import Theorems.hex_14.hex_af.Thm_ContinuousRectangleTilings_exists_wallProtectedAuxiliaryCover_of_shoulderedNativeCohort_four

/-!
# Annular room shells with removed face arms

The 3-by-3-by-3 partition leaves an edge-and-corner scaffold.
Any retained arm attaches to this scaffold. Every step crosses a full
transverse face of the literal half-open cells.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings









theorem annularRoomArms_card : annularRoomArms.card = 6 := by
  unfold annularRoomArms
  rw [Finset.card_image_of_injective]
  · simp
  · intro p q h
    have hi : p.1 = q.1 := by
      by_contra hne
      have hp := congrFun h p.1
      simp [annularArmIndex, Function.update_of_ne hne] at hp
    have hb := congrFun h p.1
    have hp : annularArmIndex p.1 p.2 p.1 = some p.2 := by simp [annularArmIndex]
    have hq : annularArmIndex q.1 q.2 p.1 = some q.2 := by rw [hi]; simp [annularArmIndex]
    exact Prod.ext hi (Option.some.inj (hp.symm.trans (hb.trans hq)))











































namespace AnnularRetainedRoom

variable {outer inner : HalfOpenLatticeBox 3} {removed : Finset AnnularRoomIndex}



















end AnnularRetainedRoom















namespace PrivateWireSpec













end PrivateWireSpec





















end ContinuousRectangleTilings

end

/-!
# Nested straight network corridors

The inner corridor retains both literal normal endpoints. Its two
transverse strips have aligned margins, giving eight shell cells.
At a matching room face the annular cross-section attaches to the
room's retained edge and corner cells, and the inner corridor meets
the removed centre arm.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings



namespace StraightCorridorShell

variable {outer core : HalfOpenLatticeBox 3} {axis : Fin 3} {g : ℤ}













end StraightCorridorShell







namespace CorridorRoomProfile

variable {outer core room roomCore : HalfOpenLatticeBox 3} {axis : Fin 3} {side : Bool}





/-- The deleted face-centre block belongs to the inner network and
shares its full transverse interval with the inner corridor. -/
theorem attach_inner_arm (A : CorridorRoomProfile outer core room roomCore axis side)
    {g : ℤ} (G : StraightCorridorShell outer core axis g) :
    FatRectangularFaceAdjacent g (annularGridCell room roomCore (annularArmIndex axis side)) core := by
  refine ⟨axis, ?_, ?_⟩
  · have hFace := A.end_face
    change (annularGridInterval room roomCore axis (annularArmIndex axis side axis)).2 = core.lower axis ∨
      core.upper axis = (annularGridInterval room roomCore axis (annularArmIndex axis side axis)).1
    have hAxis : annularArmIndex axis side axis = some side := by simp [annularArmIndex]
    rw [hAxis]
    cases side
    · exact Or.inr (G.upper_end.trans hFace)
    · exact Or.inl (hFace.trans G.lower_end.symm)
  · intro j hj
    have hu : annularArmIndex axis side j = none := by simp [annularArmIndex, Function.update_of_ne hj]
    obtain ⟨_, _, hl, hh⟩ := A.transverse j hj
    change g ≤ min ((annularGridInterval room roomCore j (annularArmIndex axis side j)).2) (core.upper j) -
      max ((annularGridInterval room roomCore j (annularArmIndex axis side j)).1) (core.lower j)
    rw [hu]
    simp only [annularGridInterval, hl, hh, min_self, max_self]
    exact G.transverse j hj none

end CorridorRoomProfile

/-- An open arm starts exactly at the full matching side of its core room. -/
theorem annularArm_attaches_roomCore {room core : HalfOpenLatticeBox 3} {g : ℤ}
    (hRoom : AnnularRoomMargins room core g) (axis : Fin 3) (side : Bool) :
    FatRectangularFaceAdjacent g core (annularGridCell room core (annularArmIndex axis side)) := by
  refine ⟨axis, ?_, ?_⟩
  · change core.upper axis = (annularGridInterval room core axis (annularArmIndex axis side axis)).1 ∨
      (annularGridInterval room core axis (annularArmIndex axis side axis)).2 = core.lower axis
    have h : annularArmIndex axis side axis = some side := by simp [annularArmIndex]
    rw [h]
    cases side
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro j hj
    have h : annularArmIndex axis side j = none := by simp [annularArmIndex, Function.update_of_ne hj]
    change g ≤ min (core.upper j) ((annularGridInterval room core j (annularArmIndex axis side j)).2) -
      max (core.lower j) ((annularGridInterval room core j (annularArmIndex axis side j)).1)
    rw [h]
    simpa only [annularGridInterval, min_self, max_self] using hRoom j none







namespace StraightCorridorShell

variable {outer core : HalfOpenLatticeBox 3} {axis : Fin 3} {g : ℤ}







end StraightCorridorShell































end ContinuousRectangleTilings

end

/-!
# A finite protected network of rooms and straight links

The disjoint primitive boxes have a literal inner network and a
protective shell. Matching profiles provide the face contacts, and
a finite connected room graph assembles those contacts globally.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators



namespace ProtectedNetworkLayout

variable {V E : Type} {g : ℤ} (L : ProtectedNetworkLayout V E g)































theorem shellPiece_subset_outer (hg : 0 < g) (p : V ⊕ E) :
    L.shellPiece p ⊆ (L.outerBox p).finsetCells :=
  (L.piece_partition hg p).2 ▸ Finset.subset_union_left























































private theorem innerAdj_symm : Symmetric L.innerAdj :=
  fun _ _ h => fatRectangularFaceAdjacent_symm g h

theorem centre_attaches_arm (v : V) (c : ↥(L.arms v)) :
    L.innerAdj (L.roomCoreSlot v) (L.roomArmSlot v c) := by
  obtain ⟨i, s, h⟩ := mem_annularRoomArms.mp (L.arms_valid v c.property)
  change FatRectangularFaceAdjacent g (L.roomCore v) (annularGridCell (L.room v) (L.roomCore v) c.val)
  rw [h]
  exact annularArm_attaches_roomCore (L.roomMargins v) i s

private theorem inner_room_cores_along_link (e : E) :
    Relation.ReflTransGen L.innerAdj (L.roomCoreSlot (L.left e)) (L.roomCoreSlot (L.right e)) := by
  let a : ↥(L.arms (L.left e)) := ⟨annularArmIndex (L.axis e) true, L.left_arm e⟩
  let b : ↥(L.arms (L.right e)) := ⟨annularArmIndex (L.axis e) false, L.right_arm e⟩
  have ha : L.innerAdj (L.roomArmSlot (L.left e) a) (L.linkCoreSlot e) :=
    (L.leftProfile e).attach_inner_arm (L.corridorShell e)
  have hb : L.innerAdj (L.roomArmSlot (L.right e) b) (L.linkCoreSlot e) :=
    (L.rightProfile e).attach_inner_arm (L.corridorShell e)
  exact (((Relation.ReflTransGen.single (L.centre_attaches_arm _ a)).tail ha).tail
    (L.innerAdj_symm hb)).tail (L.innerAdj_symm (L.centre_attaches_arm _ b))

/-- The actual core rooms, open arms, and inner corridors also form
a connected fat cell complex. -/
theorem inner_connected (v₀ : V) (hconn : ∀ v, Relation.ReflTransGen L.roomAdjacent v₀ v) :
    ∀ s : L.InnerSlot, Relation.ReflTransGen L.innerAdj (L.roomCoreSlot v₀) s := by
  have hEdge {v w : V} (h : L.roomAdjacent v w) :
      Relation.ReflTransGen L.innerAdj (L.roomCoreSlot v) (L.roomCoreSlot w) := by
    obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
    · exact L.inner_room_cores_along_link e
    · exact Relation.ReflTransGen.symmetric L.innerAdj_symm (L.inner_room_cores_along_link e)
  have hRoom (v : V) : Relation.ReflTransGen L.innerAdj (L.roomCoreSlot v₀) (L.roomCoreSlot v) := by
    induction hconn v with
    | refl => exact .refl
    | tail _ he ih => exact ih.trans (hEdge he)
  rintro ⟨v | e, a⟩
  · change Option ↥(L.arms v) at a
    cases a with
    | none => exact hRoom v
    | some a => exact (hRoom v).tail (L.centre_attaches_arm v a)
  · change Unit at a
    cases a
    let a : ↥(L.arms (L.left e)) := ⟨annularArmIndex (L.axis e) true, L.left_arm e⟩
    have hf : L.innerAdj (L.roomArmSlot (L.left e) a) (L.linkCoreSlot e) :=
      (L.leftProfile e).attach_inner_arm (L.corridorShell e)
    exact ((hRoom (L.left e)).tail (L.centre_attaches_arm _ a)).tail hf

section Finite

variable [Fintype V] [Fintype E]









theorem outerShell_eq_biUnion : L.outerShell = Finset.univ.biUnion L.shellPiece :=
  biUnion_univ_sigma _



/-- All local exclusions glue exactly. In particular the shell is the
literal finite exterior of the inner network within this arena. -/
theorem partition (hg : 0 < g) :
    Disjoint L.outerShell L.innerNetwork ∧ L.outerShell ∪ L.innerNetwork = L.arena := by
  rw [L.outerShell_eq_biUnion]
  constructor
  · apply Finset.disjoint_left.mpr
    intro u ha hb
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp hb
    by_cases he : a = b
    · subst b
      exact Finset.disjoint_left.mp (L.piece_partition hg a).1 ha hb
    · exact Finset.disjoint_left.mp (L.outer_disjoint he)
        (L.shellPiece_subset_outer hg a ha) (L.innerPiece_subset_outer hg b hb)
  · ext u
    simp only [arena, innerNetwork, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
      · exact ⟨a, L.shellPiece_subset_outer hg a ha⟩
      · exact ⟨a, L.innerPiece_subset_outer hg a ha⟩
    · rintro ⟨a, ha⟩
      rw [← (L.piece_partition hg a).2, Finset.mem_union] at ha
      exact ha.imp (fun h => ⟨a, h⟩) (fun h => ⟨a, h⟩)





theorem innerSlot_card_le :
    Fintype.card L.InnerSlot ≤ 7 * Fintype.card V + Fintype.card E := by
  rw [Fintype.card_sigma, Fintype.sum_sum_type]
  have hv (v : V) : Fintype.card (L.InnerChoice (.inl v)) ≤ 7 := by
    change Fintype.card (Option ↥(L.arms v)) ≤ 7
    rw [Fintype.card_option, Fintype.card_coe]
    have h := Finset.card_le_card (L.arms_valid v)
    rw [annularRoomArms_card] at h
    omega
  have he (e : E) : Fintype.card (L.InnerChoice (.inr e)) = 1 := by
    change Fintype.card Unit = 1
    simp
  calc
    _ ≤ (∑ _ : V, 7) + (∑ _ : E, 1) :=
      add_le_add (Finset.sum_le_sum (fun v _ => hv v)) (Finset.sum_le_sum (fun e _ => (he e).le))
    _ = _ := by simp [Nat.mul_comm]

end Finite



end ProtectedNetworkLayout



end ContinuousRectangleTilings

end

/-! Periodic base pieces of the actual lower part of a cohort converter. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton ProjectedArray



namespace CohortCoreCover

variable {M width : ℕ} {U : Finset (Site 3)}













end CohortCoreCover







theorem ProtectedNetworkLayout.roomCore_subset_innerNetwork {V E : Type} [Fintype V] [Fintype E]
    {g : ℤ} (L : ProtectedNetworkLayout V E g) (v : V) :
    (L.roomCore v).finsetCells ⊆ L.innerNetwork := by
  rw [L.innerNetwork_eq_biUnion]
  exact fun _ h => Finset.mem_biUnion.mpr ⟨L.roomCoreSlot v, Finset.mem_univ _, h⟩



end ContinuousRectangleTilings

end

/-! Internal physical holes inherit legal chart clearance from selected rooms. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings







theorem ExteriorFatChart.mark_injective_of_disjoint_cells {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) (hFat : 0 < fat) {κ : Type}
    (room : κ → HalfOpenLatticeBox 3) (mark : κ → Fin A.count)
    (hCell : ∀ i, A.cell (mark i) = room i)
    (hPair : Pairwise fun i k => Disjoint (room i).finsetCells (room k).finsetCells) : Function.Injective mark := by
  intro i k hik
  by_contra hne
  have hEq : room i = room k := (hCell i).symm.trans ((congrArg A.cell hik).trans (hCell k))
  have hPos (j : Fin 3) : (room i).lower j < (room i).upper j := by
    have hh := A.width (mark i) j
    rw [hCell i] at hh
    omega
  have hp : (room i).lower ∈ (room i).finsetCells :=
    ((room i).mem_finsetCells_iff _).mpr (fun j => ⟨le_rfl, hPos j⟩)
  exact Finset.disjoint_left.mp (hPair hne) hp (hEq ▸ hp)

end ContinuousRectangleTilings

end

/-! Exact connected inner chart for the late cohort and its incoming lead cores. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings

/-- Keep every literal room, arm and corridor as an identifiable
cell of the connected inner chart. -/
theorem ProtectedNetworkLayout.exists_innerExteriorChart
    {V E : Type} [Fintype V] [Fintype E] {g : ℤ}
    (L : ProtectedNetworkLayout V E g) (hg : 0 < g) (root : V)
    (hConn : ∀ v, Relation.ReflTransGen L.roomAdjacent root v) :
    ∃ A : ExteriorFatChart g L.innerNetwork,
      A.count = Fintype.card L.InnerSlot ∧ ∀ s : L.InnerSlot, ∃ v, A.cell v = L.innerBox s := by
  classical
  let e := (Fintype.equivFin L.InnerSlot).symm
  let box := L.innerBox ∘ e
  have hCover : (Finset.univ.biUnion fun v => (box v).finsetCells) = L.innerNetwork := by
    rw [L.innerNetwork_eq_biUnion]
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, box, Function.comp_apply]
    exact ⟨fun ⟨v, hv⟩ => ⟨e v, hv⟩, fun ⟨s, hs⟩ => ⟨e.symm s, by simpa using hs⟩⟩
  have hDis : Pairwise fun u v => Disjoint (box u).cells (box v).cells := by
    intro u v hne
    apply Set.disjoint_left.mpr
    intro x hu hv
    exact Finset.disjoint_left.mp (L.innerBox_pairwiseDisjoint hg (fun he => hne (e.injective he)))
      (((box u).mem_finsetCells_iff x).mpr hu) (((box v).mem_finsetCells_iff x).mpr hv)
  have hPaths (v : Fin (Fintype.card L.InnerSlot)) :
      Relation.ReflTransGen (fun u v => FatRectangularFaceAdjacent g (box u) (box v))
        (e.symm (L.roomCoreSlot root)) v := by
    have h := L.inner_connected root hConn (e v)
    have h' : Relation.ReflTransGen (fun u v => FatRectangularFaceAdjacent g (box u) (box v))
        (e.symm (L.roomCoreSlot root)) (e.symm (e v)) :=
      Relation.ReflTransGen.lift e.symm (fun _ _ he => by
        simpa only [box, Function.comp_apply, Equiv.apply_symm_apply] using he) h
    simpa only [Equiv.symm_apply_apply] using h'
  let A : ExteriorFatChart g L.innerNetwork :=
    ⟨Fintype.card L.InnerSlot, box, e.symm (L.roomCoreSlot root), hCover, hDis,
      fun v => L.innerCell_width (e v), hPaths⟩
  exact ⟨A, rfl, fun s => ⟨e.symm s, by simp [A, box]⟩⟩

/-- Add the actual incoming lead cores through their occupied entrance
arms. All regular array rooms and every incoming receiver cell remain
literal identifiable cells of the same regular inner chart. -/
theorem ProtectedNetworkLayout.exists_innerLeadChart
    {V E κ : Type} [Fintype V] [Fintype E] [Fintype κ] {g : ℤ}
    (L : ProtectedNetworkLayout V E g) (hg : 0 < g) (root : V)
    (hConn : ∀ v, Relation.ReflTransGen L.roomAdjacent root v)
    (outer core : κ → HalfOpenLatticeBox 3) (normal : κ → Fin 3)
    (side : κ → Bool) (into : κ → V)
    (hShell : ∀ k, StraightCorridorShell (outer k) (core k) (normal k) g)
    (hProfile : ∀ k, CorridorRoomProfile (outer k) (core k) (L.room (into k))
      (L.roomCore (into k)) (normal k) (side k))
    (hOpen : ∀ k, annularArmIndex (normal k) (side k) ∈ L.arms (into k))
    (hOutside : ∀ k, Disjoint L.innerNetwork (core k).finsetCells)
    (hPair : Pairwise fun i j => Disjoint (core i).finsetCells (core j).finsetCells) :
    ∃ A : ExteriorFatChart g (L.innerNetwork ∪ Finset.univ.biUnion fun k => (core k).finsetCells),
      A.count ≤ 7 * Fintype.card V + Fintype.card E + Fintype.card κ ∧
      (∀ s : L.InnerSlot, ∃ v, A.cell v = L.innerBox s) ∧
      ∀ k, ∃ v, A.cell v = core k := by
  classical
  obtain ⟨A, hCount, hOld⟩ := L.exists_innerExteriorChart hg root hConn
  let B (k : κ) : ExteriorFatChart g (core k).finsetCells :=
    ⟨1, fun _ => core k, 0, by simp,
      (fun i j h => (h (Subsingleton.elim i j)).elim),
      (fun _ j => by
        by_cases hj : j = normal k
        · subst j
          rw [(hShell k).lower_end, (hShell k).upper_end]
          exact (hShell k).length
        · exact (hShell k).transverse j hj none),
      (fun j => by have he : j = 0 := Subsingleton.elim _ _; subst j; exact .refl)⟩
  have hAttach (k : κ) : ∃ v w, FatRectangularFaceAdjacent g (A.cell v) ((B k).cell w) := by
    let a : ↥(L.arms (into k)) := ⟨annularArmIndex (normal k) (side k), hOpen k⟩
    obtain ⟨v, hv⟩ := hOld (L.roomArmSlot (into k) a)
    refine ⟨v, 0, ?_⟩
    rw [hv]
    exact (hProfile k).attach_inner_arm (hShell k)
  obtain ⟨C, hC, hKeep, hLead⟩ := A.attach_preserving (fun k => (core k).finsetCells) B hOutside hPair hAttach
  refine ⟨C, ?_, ?_, ?_⟩
  · rw [hC, hCount]
    simpa only [B, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using
      (Nat.add_le_add_right L.innerSlot_card_le (Fintype.card κ))
  · intro s
    obtain ⟨v, hv⟩ := hOld s
    obtain ⟨w, hw⟩ := hKeep v
    exact ⟨w, hw.trans hv⟩
  · intro k
    exact hLead k 0

end ContinuousRectangleTilings

end

/-! Extend the actual chart atlas by its two ambient walls and keep every eligible endpoint. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings



theorem EarlyWallReserve.eligibleBox_of_inset {d : ℕ} {A R : HalfOpenLatticeBox d} {reserve : ℤ}
    (h : ∀ j, A.lower j + reserve < R.lower j ∧ R.lower j ≤ R.upper j ∧ R.upper j < A.upper j - reserve) :
    EligibleBox A R reserve := by
  intro j
  obtain ⟨hl, ho, hu⟩ := h j
  exact ⟨Or.inr (Or.inr ⟨hl, ho.trans_lt hu⟩), Or.inr (Or.inr ⟨hl.trans_le ho, hu⟩)⟩

namespace EarlyWallReserve











end EarlyWallReserve

end ContinuousRectangleTilings

end

/-! Actual late regular cells and native lead cores keep their early wall reserve. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings

open EarlyWallReserve RectilinearNetworkSkeleton



theorem ExteriorFatChart.eligible_of_region_inset {fat reserve : ℤ} {U : Finset (Site 3)}
    (X : ExteriorFatChart fat U) (hFat : 0 < fat) (A : HalfOpenLatticeBox 3)
    (hIn : U ⊆ (⟨fun j => A.lower j + reserve + 1, fun j => A.upper j - reserve - 1⟩ :
      HalfOpenLatticeBox 3).finsetCells) :
    ∀ p, EligibleBox A (X.cell p) reserve := by
  intro p
  have hp (j : Fin 3) : (X.cell p).lower j < (X.cell p).upper j := by
    have h := X.width p j
    omega
  have hn := HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset hp ((X.cell_subset p).trans hIn)
  apply eligibleBox_of_inset
  intro j
  have h := hn j
  change A.lower j + reserve + 1 ≤ (X.cell p).lower j ∧ _ ∧
    (X.cell p).upper j ≤ A.upper j - reserve - 1 at h
  omega

theorem ProtectedNetworkLayout.exists_innerLeadChart_eligible
    {V E κ : Type} [Fintype V] [Fintype E] [Fintype κ] {g : ℤ}
    (L : ProtectedNetworkLayout V E g) (hg : 0 < g) (root : V)
    (hConn : ∀ v, Relation.ReflTransGen L.roomAdjacent root v)
    (outer core : κ → HalfOpenLatticeBox 3) (normal : κ → Fin 3) (side : κ → Bool) (into : κ → V)
    (hShell : ∀ k, StraightCorridorShell (outer k) (core k) (normal k) g)
    (hProfile : ∀ k, CorridorRoomProfile (outer k) (core k) (L.room (into k))
      (L.roomCore (into k)) (normal k) (side k))
    (hOpen : ∀ k, annularArmIndex (normal k) (side k) ∈ L.arms (into k))
    (hOutside : ∀ k, Disjoint L.innerNetwork (core k).finsetCells)
    (hPair : Pairwise fun i j => Disjoint (core i).finsetCells (core j).finsetCells)
    (A : HalfOpenLatticeBox 3) (reserve : ℤ)
    (hArena : L.arena ⊆ (⟨fun j => A.lower j + reserve + 1, fun j => A.upper j - reserve - 1⟩ :
      HalfOpenLatticeBox 3).finsetCells)
    (hCore : ∀ k j, A.lower j + reserve < (core k).lower j ∧ (core k).lower j ≤ (core k).upper j ∧
      (core k).upper j < A.upper j - reserve) :
    ∃ X : ExteriorFatChart g (L.innerNetwork ∪ Finset.univ.biUnion fun k => (core k).finsetCells),
      X.count ≤ 7 * Fintype.card V + Fintype.card E + Fintype.card κ ∧
      (∀ s : L.InnerSlot, ∃ v, X.cell v = L.innerBox s) ∧
      (∀ k, ∃ v, X.cell v = core k) ∧ ∀ v, EligibleBox A (X.cell v) reserve := by
  obtain ⟨X, hCount, hOld, hLead⟩ := L.exists_innerLeadChart hg root hConn outer core normal side into
    hShell hProfile hOpen hOutside hPair
  refine ⟨X, hCount, hOld, hLead, X.eligible_of_region_inset hg A ?_⟩
  apply Finset.union_subset
  · refine (show L.innerNetwork ⊆ L.arena from ?_).trans hArena
    rw [← (L.partition hg).2]
    exact Finset.subset_union_right
  · apply Finset.biUnion_subset.mpr
    intro k _
    apply HalfOpenLatticeBox.IsNestedIn.finsetCells_subset
    intro j
    have h := hCore k j
    change A.lower j + reserve + 1 ≤ (core k).lower j ∧ _ ∧ (core k).upper j ≤ A.upper j - reserve - 1
    omega

end ContinuousRectangleTilings

end

/-! Route the shouldered positive auxiliary cover through the literal regular comb atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 16000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

theorem exists_wallProtectedAuxiliaryCover_of_shoulderedRegularLeadCohort_four_p2mProof_314758ad681f {P : Finset (Box 4)} (movie : Fin 4)
    (M c d : ℕ+) (width : ℕ) (hWide : 0 < width) (hc : width ≤ c) (hd : width ≤ d) (hcd : Nat.Coprime c d) (hTilePeriod : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ D : ℕ, 0 < D ∧ ∀ (period : ℕ+)
      (_hPeriod : ∀ R ∈ auxiliaryBarPalette M c d, ∀ j, (R j : ℕ) ∣ (period : ℕ))
      (_hM : (M : ℕ) ∣ (period : ℕ)), D ≤ (period : ℕ) →
      ∀ reserve : ℕ, (period : ℤ) ∣ (reserve : ℤ) →
      ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (period : ℕ) a 1 →
      ∃ K nativeFat nativeClear : ℕ, 0 < nativeFat ∧ 0 < nativeClear ∧
      ∀ N arrayCount nativeCount : ℕ, ∃ regularFat regularClear : ℕ,
        0 < regularFat ∧ 0 < regularClear ∧
      ∀ gap depth : ℕ, nativeClear ≤ gap → regularClear ≤ gap → a * period + gap ≤ depth →
      ∃ bound : ℕ,
      ∀ W : ℕ, (period : ℕ) ≤ W → (period : ℕ) ∣ W →
      ∀ {κ V E : Type} [Fintype κ] [Fintype V] [Fintype E] {g : ℤ}
        (A : HalfOpenLatticeBox 3) (L : ProtectedNetworkLayout V E g) (root : V)
        (outer lead : κ → HalfOpenLatticeBox 3) (axis : κ → Fin 3)
        (side : κ → Bool) (into : κ → V) (cap : V)
        (input path : κ → Finset (Site 3)) (C : ∀ i, ExteriorFatChart ((nativeFat : ℤ) + 2 * (reserve : ℤ)) (path i))
        (first last : ∀ i, Fin (C i).count)
        (_F : ∀ i, CohortInputBoxChart ((nativeFat : ℤ) + 2 * (reserve : ℤ)) (input i) ((C i).cell (first i)))
        (R S : κ → HalfOpenLatticeBox 3) (front oldGap : ℕ)
        (X : PhysicalCohortArrayPattern P M movie (Finset.univ.biUnion input) (L.roomCore cap) a oldGap front arrayCount),
      let region := L.innerNetwork ∪ Finset.univ.biUnion fun i => (lead i).finsetCells
      let out := L.roomCore cap
      let branch := Finset.univ.biUnion (fun i => input i ∪ path i)
      let paddingGap := max oldGap (regularClear + 2 * reserve + 2 * (period : ℕ) + 1)
      let span := 2 * (a * (period : ℕ) + gap) + 2 * gap + K * (a * (period : ℕ) + period + gap)
      let floor := nativeFat + regularFat + depth + span + 10 * reserve + 3
      let keep := max floor (footprintPackingWidth (M : ℕ) a paddingGap arrayCount)
      let count := 2 * (N + 11 * nativeCount) + 2
      (∀ j, A.lower j + 2 * (reserve : ℤ) < A.upper j) →
      L.arena ⊆ (⟨fun j => A.lower j + (reserve : ℤ) + 1,
        fun j => A.upper j - (reserve : ℤ) - 1⟩ : HalfOpenLatticeBox 3).finsetCells →
      (∀ i j, A.lower j + (reserve : ℤ) < (lead i).lower j ∧ (lead i).lower j ≤ (lead i).upper j ∧
        (lead i).upper j < A.upper j - (reserve : ℤ)) →
      (regularFat : ℤ) + 2 * (reserve : ℤ) ≤ g → (∀ v, Relation.ReflTransGen L.roomAdjacent root v) →
      (∀ i, StraightCorridorShell (outer i) (lead i) (axis i) g) →
      (∀ i, CorridorRoomProfile (outer i) (lead i) (L.room (into i)) (L.roomCore (into i)) (axis i) (side i)) →
      (∀ i, annularArmIndex (axis i) (side i) ∈ L.arms (into i)) →
      (∀ i, Disjoint L.innerNetwork (lead i).finsetCells) →
      (Pairwise fun i j => Disjoint (lead i).finsetCells (lead j).finsetCells) →
      7 * Fintype.card V + Fintype.card E + Fintype.card κ ≤ N →
      Fintype.card κ ≤ nativeCount →
      (∀ i, (C i).count ≤ 7) → (∀ i, Disjoint (input i) (path i)) →
      (Pairwise fun i j => Disjoint (input i ∪ path i) (input j ∪ path j)) →
      (∀ i, input i ∪ path i ⊆ (R i).finsetCells) →
      (∀ i, Disjoint region (R i).finsetCells) → (∀ i j, (R i).lower j < (R i).upper j) →
      (∀ i, ((C i).cell (last i)).IsNestedIn (R i) ∧ (S i).IsNestedIn ((C i).cell (last i))) →
      (∀ i, if side i then (S i).lower (axis i) = (R i).lower (axis i)
        else (S i).upper (axis i) = (R i).upper (axis i)) →
      (∀ i, ((a * period + gap : ℕ) : ℤ) + 2 * (reserve : ℤ) ≤ (S i).upper (axis i) - (S i).lower (axis i)) →
      (∀ i j, j ≠ axis i → 2 * ((a * period + gap : ℕ) : ℤ) + 2 * (gap : ℤ) +
        ((K * (a * period + period + gap) : ℕ) : ℤ) + 2 * (reserve : ℤ) ≤ (S i).upper j - (S i).lower j) →
      (∀ i, (depth : ℤ) + 2 * (reserve : ℤ) ≤ (lead i).upper (axis i) - (lead i).lower (axis i)) →
      (∀ i j, j ≠ axis i → (lead i).lower j ≤ (S i).lower j ∧ (S i).upper j ≤ (lead i).upper j) →
      (∀ i j, j ≠ axis i → (R i).lower j ≤ (lead i).lower j ∧ (lead i).upper j ≤ (R i).upper j) →
      (∀ i, if side i then (lead i).upper (axis i) = (R i).lower (axis i)
        else (lead i).lower (axis i) = (R i).upper (axis i)) →
      (∀ i v, EarlyWallReserve.EligibleBox A ((C i).cell v) reserve) →
      (∀ i v, EarlyWallReserve.EligibleBox A ((_F i).box v) reserve) →
      (∀ i, EarlyWallReserve.EligibleBox A (R i) reserve ∧ EarlyWallReserve.EligibleBox A (S i) reserve) →
      (∀ j, (capRoomTemplateWidth (period : ℕ) keep count (2 * arrayCount * (W - (period : ℕ))) : ℤ)
        ≤ out.upper j - out.lower j) →
      region ∪ branch ⊆ A.finsetCells →
      (∀ Y : PhysicalCohortArrayPattern P M movie (Finset.univ.biUnion input)
          out a paddingGap front arrayCount,
        finiteRegionCharge (auxiliaryBarPalette M c d) ((region \ Y.region) ∪ branch) = 0) →
      ∃ Y : PhysicalCohortArrayPattern P M movie (Finset.univ.biUnion input)
        out a paddingGap front arrayCount,
      let atom (p : Fin Y.count) := arrayFootprint movie (Y.array p) a
      let collars (p : Fin Y.count) := paletteHalo (atom p) W
      let holes := Finset.univ.biUnion fun p => (collars p).finsetCells
      ∃ H : AuxiliaryBasePrimitiveCover M width bound ((region \ holes) ∪ branch),
        (∀ p, (collars p).IsNestedIn out) ∧
        (Pairwise fun p q => Disjoint (collars p).finsetCells (collars q).finsetCells) ∧
        (∀ p, (H.box p).NormalWallMargins A (H.normal p) reserve ∧
          (H.box p).NormalContactWidth A (H.normal p) reserve) := by
  classical
  obtain ⟨D, hD, solve⟩ := exists_wallProtectedAuxiliaryCover_of_shoulderedNativeCohort_four movie M c d width hWide hc hd hcd hTilePeriod
  refine ⟨D, hD, fun period hp hm hdp reserve hDiv => ?_⟩
  obtain ⟨minimum, hMin, solve⟩ := solve period hp hm hdp reserve hDiv
  refine ⟨minimum, hMin, fun a ha hMod => ?_⟩
  obtain ⟨K, nativeFat, nativeClear, hNFat, hNClear, solve⟩ := solve a ha hMod
  refine ⟨K, nativeFat, nativeClear, hNFat, hNClear, fun N arrayCount nativeCount => ?_⟩
  obtain ⟨regularFat, regularClear, hRFat, hRClear, solve⟩ := solve N arrayCount nativeCount
  refine ⟨regularFat, regularClear, hRFat, hRClear, ?_⟩
  intro gap depth hGN hGR hDepth
  obtain ⟨bound, solve⟩ := solve gap depth hGN hGR hDepth
  refine ⟨bound, ?_⟩
  intro W hW hWP κ V E _ _ _ g A L root outer lead axis side into cap input path C first last F R S front oldGap X
    region out branch paddingGap span floor keep count hRoom hArena hLeadIn hFat hConn hShell hProfile hArm hOutside hPair hCount hNative
    hC hDis hBPair hFit hOmit hPos hNest hFace hSD hSW hLD hLT hRC hShared hCCut hFCut hRSCut hSize hActive hZero
  have hr := Int.natCast_nonneg reserve
  have hrf := Int.natCast_pos.mpr hRFat
  have hf : 0 < (regularFat : ℤ) + 2 * (reserve : ℤ) := by omega
  have hg : 0 < g := hf.trans_le hFat
  obtain ⟨chart, hAN, hCell, hLead, hEligible⟩ := L.exists_innerLeadChart_eligible hg root hConn outer lead axis side into
    hShell hProfile hArm hOutside hPair A reserve hArena hLeadIn
  let B := chart.weakenFat hFat
  let box : κ ⊕ Unit → HalfOpenLatticeBox 3 := Sum.elim lead (fun _ => out)
  have hBox : ∀ t, ∃ p, B.cell p = box t := by
    rintro (i | t)
    · exact hLead i
    · exact hCell (L.roomCoreSlot cap)
  choose mark hMark using hBox
  have hRoomIn : out.finsetCells ⊆ L.innerNetwork := L.roomCore_subset_innerNetwork cap
  have hBoxes : Pairwise fun i j => Disjoint (box i).finsetCells (box j).finsetCells := by
    rintro (i | i) (j | j) hn
    · exact hPair (fun h => hn (congrArg Sum.inl h))
    · exact (hOutside i).symm.mono_right hRoomIn
    · exact (hOutside j).mono_left hRoomIn
    · exact (hn (congrArg Sum.inr (Subsingleton.elim i j))).elim
  have hMarkIn := B.mark_injective_of_disjoint_cells hf box mark hMark hBoxes
  have hLeadMark (i : κ) : B.cell (mark (.inl i)) = lead i := hMark (.inl i)
  have hArrayMark : B.cell (mark (.inr ())) = out := hMark (.inr ())
  let X' : PhysicalCohortArrayPattern P M movie (Finset.univ.biUnion input)
      (B.cell (mark (.inr ()))) a oldGap front arrayCount := hArrayMark.symm ▸ X
  have hZero' (Y : PhysicalCohortArrayPattern P M movie (Finset.univ.biUnion input)
      (B.cell (mark (.inr ()))) a paddingGap front arrayCount) :
      finiteRegionCharge (auxiliaryBarPalette M c d) ((region \ Y.region) ∪ branch) = 0 := by
    generalize B.cell (mark (.inr ())) = old at Y hArrayMark
    subst old
    exact hZero Y
  have hSize' : ∀ j, (capRoomTemplateWidth (period : ℕ) keep count (2 * arrayCount * (W - (period : ℕ))) : ℤ) ≤
      (B.cell (mark (.inr ()))).upper j - (B.cell (mark (.inr ()))).lower j := by
    rw [hArrayMark]
    exact hSize
  obtain ⟨Y, H, hNestH, hPairH, hWall⟩ :=
    solve W hW hWP A B input path C first last F R S axis side mark front oldGap X'
      hRoom hMarkIn (hAN.trans hCount) hNative hC hDis hBPair hFit hOmit hPos hNest hFace hSD hSW
      (by intro i; simpa only [hLeadMark i] using hLD i)
      (by intro i; simpa only [hLeadMark i] using hLT i)
      (by intro i; simpa only [hLeadMark i] using hRC i)
      (by intro i; simpa only [hLeadMark i] using hShared i)
      hEligible hCCut hFCut hRSCut hSize' hActive hZero'
  clear X' hZero' hSize' hMarkIn hLeadMark hMark
  generalize B.cell (mark (.inr ())) = old at Y hArrayMark
  subst old
  exact ⟨Y, H, hNestH, hPairH, hWall⟩

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_wallProtectedAuxiliaryCover_of_shoulderedRegularLeadCohort_four_p2mProof_314758ad681f := @ContinuousRectangleTilings.exists_wallProtectedAuxiliaryCover_of_shoulderedRegularLeadCohort_four_p2mProof_314758ad681f
