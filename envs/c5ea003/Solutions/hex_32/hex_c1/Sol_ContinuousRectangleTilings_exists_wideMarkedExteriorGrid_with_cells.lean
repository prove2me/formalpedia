-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_wideMarkedExteriorGrid_with_cells
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:57:56.524937+00:00
-- url     : https://prove2.me/submissions/3c0dcae0-6ff4-4888-975f-b6052da18ef7

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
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
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_e9.hex_e2.Def_RectangleTilingsNativeTrackGridChart
import Definitions.hex_e6.hex_50.Def_RectangleTilingsNativeCoreDeliveryChart
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The exact finite grid of an exceptional native node and its staggered tracks. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton







theorem bentTrackChartLevels_card {I : Type} [Fintype I] (A : HalfOpenLatticeBox 3)
    (B : I → HalfOpenLatticeBox 3) (j : Fin 3) :
    (bentTrackChartLevels A B j).card ≤ 2 + 2 * Fintype.card I := by
  classical
  let S := Finset.univ.biUnion (fun k : I => {(B k).lower j, (B k).upper j})
  have hs : S.card ≤ 2 * Fintype.card I := calc
    _ ≤ ∑ k : I, ({(B k).lower j, (B k).upper j} : Finset ℤ).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : I, 2 := Finset.sum_le_sum (fun _ _ => Finset.card_insert_le _ _)
    _ = _ := by simp [Nat.mul_comm]
  have hu := Finset.card_insert_le (A.upper j) S
  have hl := Finset.card_insert_le (A.lower j) (insert (A.upper j) S)
  change (insert (A.lower j) (insert (A.upper j) S)).card ≤ _
  omega









end ContinuousRectangleTilings

end

/-! Exact local chart with delivered cores and a wide marked outlet cell. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton









/-- Build the constrained local chart and retain the actual corner
cell used for a late-spaced outgoing packet. Its three side lengths
are the literal distances to the nearest endpoint levels. -/
theorem exists_wideMarkedExteriorGrid_with_cells_p2mProof_211d914b5d9b {I : Type} [Fintype I]
    (A : HalfOpenLatticeBox 3) (box : I → HalfOpenLatticeBox 3) (s : Fin 3 → Bool)
    (fat : ℕ) (room : Fin 3 → ℕ) (hFat : 0 < fat) (K : ℕ) (hCount : Fintype.card I ≤ K) :
    let levels := bentTrackChartLevels A box
    let U := cohortCommonExterior A Finset.univ box
    (∀ j x y, x ∈ levels j → y ∈ levels j → x < y → (fat : ℤ) ≤ y - x) →
    (∀ j x, x ∈ levels j →
      if s j then A.lower j < x → (room j : ℤ) ≤ x - A.lower j
      else x < A.upper j → (room j : ℤ) ≤ A.upper j - x) →
    (∀ t, if s 0 then A.lower 0 < (box t).lower 0 else (box t).upper 0 < A.upper 0) →
    (∀ j, A.lower j < A.upper j) →
    RegionPathConnected WireGridAdjacent (U : Set (Site 3)) →
    ∃ C : ExteriorFatChart fat U, C.count ≤ ((2 + 2 * K) * (2 + 2 * K)) ^ 3 ∧
      (∀ t, (C.cell t).IsGridCell levels) ∧
      ∃ v : Fin C.count, (C.cell v).IsNestedIn A ∧
        (∀ j, if s j then (C.cell v).lower j = A.lower j else (C.cell v).upper j = A.upper j) ∧
        (∀ j, (room j : ℤ) ≤ (C.cell v).upper j - (C.cell v).lower j) := by
  classical
  intro levels U hGap hRoom hBefore hAPos hConn
  have hN (j : Fin 3) : (levels j).card ≤ 2 + 2 * K := by
    have h := bentTrackChartLevels_card A box j
    change (levels j).card ≤ _ at h
    omega
  have hLevels (j : Fin 3) : A.lower j ∈ levels j ∧ A.upper j ∈ levels j := by
    simp [levels, bentTrackChartLevels]
  have hObs (t : I) (_ : t ∈ Finset.univ) (j : Fin 3) :
      (box t).lower j ∈ levels j ∧ (box t).upper j ∈ levels j := by
    have hl : (box t).lower j ∈ Finset.univ.biUnion (fun k => {(box k).lower j, (box k).upper j}) :=
      Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, Finset.mem_insert_self _ _⟩
    have hu : (box t).upper j ∈ Finset.univ.biUnion (fun k => {(box k).lower j, (box k).upper j}) :=
      Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hl),
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)⟩
  let x := reflectedFarCorner A s
  have hx : x ∈ U := by
    refine Finset.mem_sdiff.mpr ⟨(A.mem_finsetCells_iff x).mpr ?_, ?_⟩
    · intro j
      have hj := hAPos j
      cases hs : s j <;> simp [x, reflectedFarCorner, hs] <;> omega
    · intro hOut
      obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hOut
      have ht₀ := ((box t).mem_finsetCells_iff x).mp ht 0
      have hB := hBefore t
      cases hs : s 0 <;> simp [x, reflectedFarCorner, hs] at ht₀ hB <;> omega
  obtain ⟨n, cell, root, hBound, hCover, hDisj, hWidths, hGrid, hPaths⟩ :=
    exists_fatCohortCommonExterior_grid_with_grid levels A Finset.univ box (2 + 2 * K) fat
      hN hLevels hObs hGap hConn ⟨x, hx⟩
  let C : ExteriorFatChart fat U := ⟨n, cell, root, hCover, hDisj, hWidths, hPaths⟩
  have hx' : x ∈ (Finset.univ.biUnion fun v => (cell v).finsetCells) := hCover.symm ▸ hx
  obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hx'
  have hPos (j : Fin 3) : (cell v).lower j < (cell v).upper j := by
    have hw := hWidths v j
    have hf := Int.natCast_pos.mpr hFat
    omega
  have hBounds := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hPos
    ((C.cell_subset v).trans (show U ⊆ A.finsetCells from Finset.sdiff_subset))
  have hEdge (j : Fin 3) : if s j then (cell v).lower j = A.lower j else (cell v).upper j = A.upper j := by
    have h := ((cell v).mem_finsetCells_iff x).mp hv j
    obtain ⟨hl, hu⟩ := hBounds j
    cases hs : s j <;> simp [x, reflectedFarCorner, hs] at h ⊢ <;> omega
  refine ⟨C, hBound, hGrid, v, fun j => ⟨(hBounds j).1, (hPos j).le, (hBounds j).2⟩, hEdge, ?_⟩
  intro j
  have he := hEdge j
  have hg := hGrid v j
  have hp := hPos j
  cases hs : s j
  · simp only [hs, Bool.false_eq_true, if_false] at he
    have h := hRoom j ((cell v).lower j) hg.1
    simp only [hs, Bool.false_eq_true, if_false] at h
    change (room j : ℤ) ≤ (cell v).upper j - (cell v).lower j
    exact he.symm ▸ h (he ▸ hp)
  · simp only [hs, if_true] at he
    have h := hRoom j ((cell v).upper j) hg.2.1
    simp only [hs, if_true] at h
    change (room j : ℤ) ≤ (cell v).upper j - (cell v).lower j
    exact he.symm ▸ h (he ▸ hp)





end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_wideMarkedExteriorGrid_with_cells_p2mProof_211d914b5d9b := @ContinuousRectangleTilings.exists_wideMarkedExteriorGrid_with_cells_p2mProof_211d914b5d9b
