-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_waitingChart_with_owned_rooms
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:06:11.312614+00:00
-- url     : https://prove2.me/submissions/0c9d3697-2e62-4f0d-92a3-7d9d365a3e8f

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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_ff.hex_f6.Def_RectangleTilingsWholeRoomAttachment
import Definitions.hex_ff.hex_ad.Def_RectangleTilingsWaitingChartOwnership
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Theorems.hex_95.hex_6b.Thm_ContinuousRectangleTilings_ExteriorFatChart_face_of_wide_disjoint_room
import Theorems.hex_c9.hex_7b.Thm_ContinuousRectangleTilings_ExteriorFatChart_attach_preserving
import Theorems.hex_91.hex_88.Thm_ContinuousRectangleTilings_exists_centralForeignChart_with_collars

/-!
# A central physical chart with arbitrarily long foreign rods

Only regular enclosure endpoints enter the coarse grid. Each raw foreign
face is retained in an independent annular chart. Actual clipped collars
prove the coarse exterior connected, and actual free enclosure faces
attach every local chart. No raw global endpoint-spacing hypothesis is used.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes ProjectedRodExterior







theorem exists_centralForeignChart {V ι : Type} [Fintype V]
    (fat C : ℕ) (hFat : 0 < fat) (hC : 0 < C) (hWide : 27 * fat < C)
    (B : HalfOpenLatticeBox 3) (W : V → HalfOpenLatticeBox 3) (I : Finset ι)
    (R : ι → HalfOpenLatticeBox 3)
    (hB : ∀ j, (C : ℤ) ≤ B.upper j - B.lower j)
    (hWEndpoints : ∀ v, HasRegularEndpoints B C (W v))
    (hWConnected : RegionPathConnected LatticeUnitAdjacent
      (B.cells \ ((Finset.univ.biUnion fun v => (W v).finsetCells) : Set (Site 3))))
    (hWNonempty : (B.finsetCells \ Finset.univ.biUnion (fun v => (W v).finsetCells)).Nonempty)
    (hNest : ∀ r ∈ I, (R r).IsNestedIn B)
    (hInner : ∀ r ∈ I, ∀ j, (C : ℤ) ≤ (R r).upper j - (R r).lower j)
    (hNonspan : ∀ r ∈ I, NonspanningTwo B (R r))
    (hLower : ∀ r ∈ I, ∀ j, (R r).lower j = B.lower j ∨ 4 * (C : ℤ) ≤ (R r).lower j - B.lower j)
    (hUpper : ∀ r ∈ I, ∀ j, (R r).upper j = B.upper j ∨ 4 * (C : ℤ) ≤ B.upper j - (R r).upper j)
    (hPair : (I : Set ι).Pairwise fun r t => (R r).SeparatedBy (R t) (6 * (C : ℤ) + 1))
    (hClear : ∀ r ∈ I, ∀ v, (R r).SeparatedBy (W v) (3 * (C : ℤ) + 1)) :
    ∃ A : ExteriorFatChart fat (B.finsetCells \
      ((Finset.univ.biUnion fun v => (W v).finsetCells) ∪ I.biUnion fun r => (R r).finsetCells)),
      A.count ≤ ((2 * (Fintype.card V + I.card) + 2) * (2 * (Fintype.card V + I.card) + 2)) ^ 3 + 27 * I.card := by
  obtain ⟨A, hCount, _⟩ := exists_centralForeignChart_with_collars fat C hFat hC hWide B W I R
    hB hWEndpoints hWConnected hWNonempty hNest hInner hNonspan hLower hUpper hPair hClear
  exact ⟨A, hCount⟩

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

/-! Whole native rooms can be retained as actual cells of an exterior chart.
The attachment uses finite interval avoidance, not an assumed global cut grid. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings







/-- Attach whole exposed rooms simultaneously, retaining each room as
one actual cell and preserving all existing cells. -/
theorem ExteriorFatChart.attach_wholeRooms {ι : Type} [Fintype ι]
    {fat : ℕ} {region : Finset (Site 3)} (A : ExteriorFatChart fat region)
    (W : ι → HalfOpenLatticeBox 3)
    (hWidth : ∀ i j, (fat : ℤ) ≤ (W i).upper j - (W i).lower j)
    (hPos : ∀ i j, (W i).lower j < (W i).upper j)
    (hWide : ∀ i j, ((A.count * fat : ℕ) : ℤ) < (W i).upper j - (W i).lower j)
    (hDis : ∀ i, Disjoint region (W i).finsetCells)
    (hPair : Pairwise fun i k => Disjoint (W i).finsetCells (W k).finsetCells)
    (hFree : ∀ i, ∃ axis : Fin 3, ∃ reflected : Bool,
      ∀ x : Site 3, (∀ j ≠ axis, (W i).lower j ≤ x j ∧ x j < (W i).upper j) →
        x axis = (if reflected then (W i).lower axis - 1 else (W i).upper axis) → x ∈ region) :
    ∃ B : ExteriorFatChart fat (region ∪ Finset.univ.biUnion fun i => (W i).finsetCells),
      B.count = A.count + Fintype.card ι ∧
      (∀ v : Fin A.count, ∃ w, B.cell w = A.cell v) ∧
      ∃ owner : ι → Fin B.count, ∀ i, B.cell (owner i) = W i := by
  classical
  let patch (i : ι) := ExteriorFatChart.wholeRoom fat (W i) (hWidth i)
  have hFace (i : ι) : ∃ v w, FatRectangularFaceAdjacent fat (A.cell v) ((patch i).cell w) := by
    obtain ⟨axis, reflected, hFree⟩ := hFree i
    obtain ⟨v, hv⟩ := A.face_of_wide_disjoint_room (W i) axis reflected (hPos i)
      (fun j _ => hWide i j) (hDis i) hFree
    exact ⟨v, (patch i).root, hv⟩
  obtain ⟨B, hCount, hOld, hNew⟩ := A.attach_preserving (fun i => (W i).finsetCells)
    patch hDis hPair hFace
  have hOwner (i : ι) : ∃ w, B.cell w = W i := hNew i (patch i).root
  refine ⟨B, ?_, hOld, fun i => (hOwner i).choose, fun i => (hOwner i).choose_spec⟩
  simpa only [patch, ExteriorFatChart.wholeRoom, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one] using hCount

end ContinuousRectangleTilings

end

/-! Construct actual retained owner cells for bounded waiting obstacles,
while arbitrarily long separated lane enclosures remain removed. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedRodExterior









/-- Every site immediately across a rectangular face avoids every
one-separated obstacle, including tangential points away from the corner. -/
theorem HalfOpenLatticeBox.face_neighbor_avoids
    (W R : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool)
    (hPos : ∀ j, W.lower j < W.upper j) (x : Site 3)
    (hTang : ∀ j ≠ axis, W.lower j ≤ x j ∧ x j < W.upper j)
    (hPlane : x axis = (if reflected then W.lower axis - 1 else W.upper axis))
    (hSep : W.SeparatedBy R 1) : x ∉ R.finsetCells := by
  intro hx
  have hr := (R.mem_finsetCells_iff _).mp hx
  obtain ⟨j, hs | hs⟩ := hSep
  all_goals
    have hp := hPos j
    have hxj := hr j
    by_cases hj : j = axis
    · subst j
      cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hPlane <;> omega
    · have ht := hTang j hj
      omega

private theorem short_room_free_face
    (B W : HalfOpenLatticeBox 3) (hNest : W.IsNestedIn B)
    (hShort : W.upper 0 - W.lower 0 < B.upper 0 - B.lower 0) :
    ∃ reflected : Bool, if reflected then B.lower 0 < W.lower 0 else W.upper 0 < B.upper 0 := by
  by_cases h : W.upper 0 < B.upper 0
  · exact ⟨false, h⟩
  · refine ⟨true, ?_⟩
    have hn := hNest 0
    simp only [if_true]
    omega

private theorem exposed_room_face {V ι : Type} [Fintype V]
    (B : HalfOpenLatticeBox 3) (W : V → HalfOpenLatticeBox 3)
    (I : Finset ι) (R : ι → HalfOpenLatticeBox 3) (v : V)
    (hNest : (W v).IsNestedIn B) (hPos : ∀ j, (W v).lower j < (W v).upper j)
    (hShort : (W v).upper 0 - (W v).lower 0 < B.upper 0 - B.lower 0)
    (hPair : ∀ k, k ≠ v → (W v).SeparatedBy (W k) 1)
    (hClear : ∀ r ∈ I, (W v).SeparatedBy (R r) 1) :
    ∃ reflected : Bool, ∀ x : Site 3,
      (∀ j ≠ (0 : Fin 3), (W v).lower j ≤ x j ∧ x j < (W v).upper j) →
      x 0 = (if reflected then (W v).lower 0 - 1 else (W v).upper 0) →
      x ∈ B.finsetCells \ ((Finset.univ.biUnion fun k => (W k).finsetCells) ∪
        I.biUnion fun r => (R r).finsetCells) := by
  classical
  obtain ⟨reflected, hFace⟩ := short_room_free_face B (W v) hNest hShort
  refine ⟨reflected, fun x hTang hPlane => ?_⟩
  apply Finset.mem_sdiff.mpr
  constructor
  · apply (B.mem_finsetCells_iff _).mpr
    intro j
    by_cases hj : j = 0
    · subst j
      have hn := hNest 0
      have hp := hPos 0
      cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hFace hPlane <;> omega
    · exact ⟨(hNest j).1.trans (hTang j hj).1, (hTang j hj).2.trans_le (hNest j).2.2⟩
  · intro hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hx
      by_cases he : k = v
      · subst k
        have hh := ((W v).mem_finsetCells_iff _).mp hk 0
        cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hPlane <;> omega
      · exact (W v).face_neighbor_avoids (W k) 0 reflected hPos x hTang hPlane (hPair k he) hk
    · obtain ⟨r, hr, hx⟩ := Finset.mem_biUnion.mp hx
      exact (W v).face_neighbor_avoids (R r) 0 reflected hPos x hTang hPlane (hClear r hr) hx

/-- Complete geometric ownership: the output chart is the exact lane
complement, and every whole bounded native room is one retained cell.
All ownership and free-face contacts are constructed from the boxes. -/
theorem exists_waitingChart_with_owned_rooms_p2mProof_02fbdbd93a68 {V ι : Type} [Fintype V]
    (fat C : ℕ) (hFat : 0 < fat) (hC : 0 < C) (hGrid : 27 * fat < C)
    (B : HalfOpenLatticeBox 3) (W : V → HalfOpenLatticeBox 3)
    (I : Finset ι) (R : ι → HalfOpenLatticeBox 3)
    (hWide : waitingExteriorCount (Fintype.card V) I.card * fat < C)
    (hB : ∀ j, (C : ℤ) ≤ B.upper j - B.lower j)
    (hWEndpoints : ∀ v, HasRegularEndpoints B C (W v))
    (hWNest : ∀ v, (W v).IsNestedIn B)
    (hWWidth : ∀ v j, (C : ℤ) ≤ (W v).upper j - (W v).lower j)
    (hWShort : ∀ v j, (W v).upper j - (W v).lower j < B.upper j - B.lower j)
    (hWPair : Pairwise fun v w => (W v).SeparatedBy (W w) 1)
    (hNest : ∀ r ∈ I, (R r).IsNestedIn B)
    (hInner : ∀ r ∈ I, ∀ j, (C : ℤ) ≤ (R r).upper j - (R r).lower j)
    (hNonspan : ∀ r ∈ I, NonspanningTwo B (R r))
    (hLower : ∀ r ∈ I, ∀ j, (R r).lower j = B.lower j ∨ 4 * (C : ℤ) ≤ (R r).lower j - B.lower j)
    (hUpper : ∀ r ∈ I, ∀ j, (R r).upper j = B.upper j ∨ 4 * (C : ℤ) ≤ B.upper j - (R r).upper j)
    (hPair : (I : Set ι).Pairwise fun r t => (R r).SeparatedBy (R t) (6 * (C : ℤ) + 1))
    (hClear : ∀ r ∈ I, ∀ v, (R r).SeparatedBy (W v) (3 * (C : ℤ) + 1)) :
    ∃ A : ExteriorFatChart fat (B.finsetCells \ I.biUnion fun r => (R r).finsetCells),
      A.count ≤ waitingExteriorCount (Fintype.card V) I.card + Fintype.card V ∧
      ∃ owner : V → Fin A.count, Function.Injective owner ∧
        ∀ v, A.cell (owner v) = W v := by
  classical
  have hC' : (0 : ℤ) < C := Int.natCast_pos.mpr hC
  have hWPos (v : V) (j : Fin 3) : (W v).lower j < (W v).upper j := by
    have hw := hWWidth v j
    omega
  have hWNonspan (v : V) : NonspanningTwo B (W v) := by
    have hg (j : Fin 3) : B.lower j < (W v).lower j ∨ (W v).upper j < B.upper j := by
      have hn := hWNest v j
      have hs := hWShort v j
      omega
    exact ⟨0, 1, by decide, hg 0, hg 1⟩
  have hWC : RegionPathConnected LatticeUnitAdjacent
      (B.cells \ ((Finset.univ.biUnion fun v => (W v).finsetCells) : Set (Site 3))) := by
    have hp := connected_exterior Finset.univ B W (fun v _ => hWNest v)
      (fun v _ => hWPos v) (fun v _ => hWNonspan v) (fun v _ w _ h => hWPair h)
    have he : (cohortCommonExterior B Finset.univ W : Set (Site 3)) =
        B.cells \ ((Finset.univ.biUnion fun v => (W v).finsetCells) : Set (Site 3)) := by
      ext x
      simp only [cohortCommonExterior, Finset.mem_coe, Finset.mem_sdiff,
        HalfOpenLatticeBox.mem_finsetCells_iff, Set.mem_diff]
    rw [he] at hp
    intro u v hu hv
    apply Relation.ReflTransGen.mono ?_ (hp hu hv)
    rintro x z ⟨hx, hz, axis, hs, he⟩
    exact ⟨hx, hz, axis, hs.imp Eq.symm Eq.symm, he⟩
  have hWNe : (B.finsetCells \ Finset.univ.biUnion fun v => (W v).finsetCells).Nonempty := by
    cases isEmpty_or_nonempty V with
    | inl he =>
      letI := he
      refine ⟨B.lower, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
      · apply (B.mem_finsetCells_iff _).mpr
        intro j
        have hb := hB j
        exact ⟨le_rfl, by omega⟩
      · simp
    | inr he =>
      let v : V := Classical.choice he
      obtain ⟨reflected, hFace⟩ := short_room_free_face B (W v) (hWNest v) (hWShort v 0)
      exact ⟨_, enclosureFaceNeighborSite_mem_exterior B Finset.univ W v (Finset.mem_univ _)
        (W v) rfl 0 reflected (hWNest v) (hWPos v) hFace
        (fun k _ hk => hWPair hk.symm)⟩
  obtain ⟨A, hCount⟩ := exists_centralForeignChart fat C hFat hC hGrid B W I R hB
    hWEndpoints hWC hWNe hNest hInner hNonspan hLower hUpper hPair hClear
  let exterior := B.finsetCells \ ((Finset.univ.biUnion fun v => (W v).finsetCells) ∪
    I.biUnion fun r => (R r).finsetCells)
  have hDis (v : V) : Disjoint exterior (W v).finsetCells := by
    apply Finset.disjoint_left.mpr
    intro x hx hv
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hv⟩))
  have hFace (v : V) : ∃ axis : Fin 3, ∃ reflected : Bool, ∀ x : Site 3,
      (∀ j ≠ axis, (W v).lower j ≤ x j ∧ x j < (W v).upper j) →
      x axis = (if reflected then (W v).lower axis - 1 else (W v).upper axis) → x ∈ exterior := by
    obtain ⟨reflected, h⟩ := exposed_room_face B W I R v (hWNest v) (hWPos v) (hWShort v 0)
      (fun k hk => hWPair hk.symm)
      (fun r hr => by
        obtain ⟨j, hs | hs⟩ := hClear r hr v
        · exact ⟨j, Or.inr (by omega)⟩
        · exact ⟨j, Or.inl (by omega)⟩)
    exact ⟨0, reflected, h⟩
  have hFatC : fat ≤ C := by omega
  obtain ⟨D, hDCount, _, owner, hOwner⟩ := A.attach_wholeRooms W
    (fun v j => (Int.ofNat_le.mpr hFatC).trans (hWWidth v j)) hWPos
    (fun v j => (Int.ofNat_lt.mpr (lt_of_le_of_lt (Nat.mul_le_mul_right fat hCount) hWide)).trans_le
      (hWWidth v j)) hDis (fun _ _ h => (hWPair h).disjoint_finsetCells (by omega)) hFace
  have hExact : exterior ∪ Finset.univ.biUnion (fun v => (W v).finsetCells) =
      B.finsetCells \ I.biUnion (fun r => (R r).finsetCells) := by
    ext x
    simp only [exterior, Finset.mem_union, Finset.mem_sdiff]
    have hWIn : x ∈ Finset.univ.biUnion (fun v => (W v).finsetCells) → x ∈ B.finsetCells := by
      rintro hx
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hx
      exact (B.mem_finsetCells_iff _).mpr (fun j =>
        ⟨(hWNest v j).1.trans (((W v).mem_finsetCells_iff _).mp hv j).1,
          (((W v).mem_finsetCells_iff _).mp hv j).2.trans_le (hWNest v j).2.2⟩)
    have hWR : Disjoint (Finset.univ.biUnion fun v => (W v).finsetCells)
        (I.biUnion fun r => (R r).finsetCells) := by
      apply Finset.disjoint_left.mpr
      intro y hy hz
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨r, hr, hz⟩ := Finset.mem_biUnion.mp hz
      exact Finset.disjoint_left.mp ((hClear r hr v).disjoint_finsetCells (by omega)) hz hv
    have hn : x ∈ Finset.univ.biUnion (fun v => (W v).finsetCells) →
        x ∉ I.biUnion (fun r => (R r).finsetCells) :=
      fun hx hz => Finset.disjoint_left.mp hWR hx hz
    tauto
  have hOwnerInj := D.mark_injective_of_disjoint_cells (Int.natCast_pos.mpr hFat) W owner hOwner
    (fun _ _ h => (hWPair h).disjoint_finsetCells (by omega))
  have hBound : D.count ≤ waitingExteriorCount (Fintype.card V) I.card + Fintype.card V := by
    rw [hDCount]
    exact Nat.add_le_add_right hCount _
  have hPackage : ∃ D : ExteriorFatChart fat
      (exterior ∪ Finset.univ.biUnion fun v => (W v).finsetCells),
      D.count ≤ waitingExteriorCount (Fintype.card V) I.card + Fintype.card V ∧
      ∃ owner : V → Fin D.count, Function.Injective owner ∧
        ∀ v, D.cell (owner v) = W v := ⟨D, hBound, owner, hOwnerInj, hOwner⟩
  exact hExact ▸ hPackage



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_waitingChart_with_owned_rooms_p2mProof_02fbdbd93a68 := @ContinuousRectangleTilings.exists_waitingChart_with_owned_rooms_p2mProof_02fbdbd93a68
