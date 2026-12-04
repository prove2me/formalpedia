-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_upperCapArrayCollars_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:22:51.045298+00:00
-- url     : https://prove2.me/submissions/3c26ca17-3cc9-469e-86a0-a0d97e0491b5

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
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Theorems.hex_f9.hex_fe.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_boundedCapCollar_four

/-! Join the actual outer cap core to its separate physical collars. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

/-- A disjoint family of enclosure complements and the interior collar
shells together leave exactly the original physical columns. -/
theorem collar_cores_cover_puncture {ι : Type*} (I : Finset ι) (base : Finset (Site 3))
    (outer inner : ι → Finset (Site 3))
    (hInside : ∀ p ∈ I, inner p ⊆ outer p) (hBase : ∀ p ∈ I, outer p ⊆ base)
    (hSep : (I : Set ι).PairwiseDisjoint outer) :
    let core := base \ I.biUnion outer
    let shell (p : ι) := outer p \ inner p
    Disjoint core (I.biUnion shell) ∧
    (I : Set ι).PairwiseDisjoint shell ∧
    core ∪ I.biUnion shell = base \ I.biUnion inner := by
  intro core shell
  refine ⟨?_, fun p hp q hq hn => (hSep hp hq hn).mono Finset.sdiff_subset Finset.sdiff_subset, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hv⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_biUnion.mpr ⟨p, hp, (Finset.mem_sdiff.mp hv).1⟩)
  · ext u
    simp only [core, shell, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion]
    constructor
    · rintro (⟨hb, hO⟩ | ⟨p, hp, hu, hi⟩)
      · exact ⟨hb, fun ⟨p, hp, h⟩ => hO ⟨p, hp, hInside p hp h⟩⟩
      · refine ⟨hBase p hp hu, ?_⟩
        rintro ⟨q, hq, hv⟩
        by_cases h : p = q
        · subst q; exact hi hv
        · exact Finset.disjoint_left.mp (hSep hp hq h) hu (hInside q hq hv)
    · rintro ⟨hb, hI⟩
      by_cases hO : ∃ p ∈ I, u ∈ outer p
      · obtain ⟨p, hp, hu⟩ := hO
        exact Or.inr ⟨p, hp, hu, fun h => hI ⟨p, hp, h⟩⟩
      · exact Or.inl ⟨hb, hO⟩





end ContinuousRectangleTilings

end

/-! Treat each held upper-cap array atom as its own literal inner column.
The positive cap collar exports at a fixed transverse clearance, and its
period charge leaves the cap auxiliary ledger unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 8100000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray StationaryColumnCollar
open scoped BigOperators Classical

theorem TwoAxisCondition.exists_upperCapArrayCollars_four_p2mProof_eb6c8ebc406a {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ V ∈ P, ∀ j, (V j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (radius : ℤ) (hRadius : 0 ≤ radius) (pad : ℕ) :
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ (base : HalfOpenLatticeBox 3) (scale height W margin pairGap : ℕ) (start space : ℤ)
      (U : ArrayBoundary P movie scale),
    let box (p : ArrayCarrier P) := arrayFootprint movie (U.atom p) scale
    let outer (p : ArrayCarrier P) := ambientColumnCollar base (box p) W
    minimum ≤ scale → minimum ≤ W → minimum ≤ height → pad ≤ W → (M : ℕ) ∣ W → 0 ≤ space →
    space + 2 * radius + (M : ℤ) < (W : ℤ) →
    (∀ p ∈ U.carriers, ∀ j, base.lower j + ((W + max margin pad : ℕ) : ℤ) ≤ (box p).lower j ∧
      (box p).upper j + ((W + max margin pad : ℕ) : ℤ) ≤ base.upper j) →
    ((U.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (box p).SeparatedBy (box q) ((pairGap + 2 * W : ℕ) : ℤ)) →
    (∀ p ∈ U.carriers, (box p).IsNestedIn (outer p) ∧ (outer p).IsNestedIn base) ∧
    ((U.carriers : Set (ArrayCarrier P)).Pairwise fun p q => (outer p).SeparatedBy (outer q) (pairGap : ℤ)) ∧
    (∀ p ∈ U.carriers, ∀ Q : HalfOpenLatticeBox 3, Q.IsNestedIn base → (∀ j, Q.lower j < Q.upper j) →
      Q.SeparatedBy (outer p) 0 → Q.SeparatedBy (box p) space) ∧
    (∃ S : ∀ p : ↥U.carriers, CapCollarPrimitives P M movie start height radius space (outer p.val) (box p.val),
      ∀ p q, let j := (S p).normal q
        (pad : ℤ) ≤ ((S p).box q).upper j - ((S p).box q).lower j ∧
        base.lower j + (pad : ℤ) ≤ ((S p).box q).lower j ∧ ((S p).box q).upper j + (pad : ℤ) ≤ base.upper j) ∧
    (∀ V : Finset (Site 3), (∀ p ∈ U.carriers, (outer p).finsetCells ⊆ V) →
      finiteRegionCharge (periodPalette M) (V \ U.footprintSupport) =
        finiteRegionCharge (periodPalette M) (V \ U.carriers.biUnion (fun p => (outer p).finsetCells))) := by
  obtain ⟨minimum, hMin, build⟩ := hP.exists_boundedCapCollar_four M hM radius hRadius pad
  refine ⟨minimum, hMin, ?_⟩
  intro base scale height W margin pairGap start space U box outer hScale hW hHeight hPadW hPeriod hSpace hWide hInset hPair
  have hBox (p : ↥U.carriers) (j : Fin 3) : (minimum : ℤ) ≤ (box p.val).upper j - (box p.val).lower j := by
    change (minimum : ℤ) ≤ (arrayFootprint movie (U.atom p.val) scale).upper j -
      (arrayFootprint movie (U.atom p.val) scale).lower j
    rw [arrayFootprint_width]
    exact Int.ofNat_le.mpr (hScale.trans (Nat.le_mul_of_pos_right _ (deleteAxisBox movie (U.atom p.val).tile.val j).pos))
  have hCut (p : ↥U.carriers) (j : Fin 3) : (box p.val).lower j < (box p.val).upper j := by
    have hw := hBox p j
    have h0 := Int.natCast_pos.mpr hMin
    omega
  have chooseCol (p : ↥U.carriers) := by
    have hInset := hInset p.val p.property
    have hNest : (box p.val).IsNestedIn base := by
      intro j
      have h := hInset j
      have h0 := Int.natCast_nonneg (W + max margin pad)
      exact ⟨by omega, (hCut p j).le, by omega⟩
    have hSmaller (j : Fin 3) : (box p.val).upper j - (box p.val).lower j < base.upper j - base.lower j := by
      have h := hInset j
      have h0 : (W : ℤ) ≤ ((W + max margin pad : ℕ) : ℤ) := Int.ofNat_le.mpr (Nat.le_add_right _ _)
      have hPos := Int.natCast_pos.mpr (hMin.trans_le hW)
      omega
    exact build base (box p.val) movie start height W margin space hNest (hBox p) hSmaller
      (fun j => ⟨Or.inr (by have := (hInset j).1; omega), Or.inr (by have := (hInset j).2; omega)⟩)
      hPeriod hW hHeight hSpace hWide
  choose hIn hOut hOuterWidth hGrow hWall hOutside S hSM using chooseCol
  have hSep (p q : ArrayCarrier P) (hp : p ∈ U.carriers) (hq : q ∈ U.carriers) (hpq : p ≠ q) :
      (outer p).SeparatedBy (outer q) (pairGap : ℤ) := by
    obtain ⟨j, hj⟩ := hPair hp hq hpq
    have hp := hGrow ⟨p, hp⟩ j
    have hq := hGrow ⟨q, hq⟩ j
    change (box p).lower j - (outer p).lower j ≤ (W : ℤ) ∧ (outer p).upper j - (box p).upper j ≤ (W : ℤ) at hp
    change (box q).lower j - (outer q).lower j ≤ (W : ℤ) ∧ (outer q).upper j - (box q).upper j ≤ (W : ℤ) at hq
    refine ⟨j, ?_⟩
    rcases hj with hj | hj
    · push_cast at hj
      exact Or.inl (by omega)
    · push_cast at hj
      exact Or.inr (by omega)
  refine ⟨(fun p hp => ⟨hIn ⟨p, hp⟩, hOut ⟨p, hp⟩⟩), (fun p hp q hq hn => hSep p q hp hq hn),
    (fun p hp => hOutside ⟨p, hp⟩), ⟨S, ?_⟩, ?_⟩
  · intro p q j
    have h := hSM p q
    have hNormal := (S p).normal_bounds q
    have hGap (b : Bool) : (annularGridInterval (outer p.val) (box p.val) j (some b)).2 -
        (annularGridInterval (outer p.val) (box p.val) j (some b)).1 = (W : ℤ) := by
      have hm := hInset p.val p.property j
      have hp := Int.natCast_pos.mpr (hMin.trans_le hW)
      have hBudget : (W : ℤ) ≤ ((W + max margin pad : ℕ) : ℤ) := Int.ofNat_le.mpr (Nat.le_add_right _ _)
      have hl : (box p.val).lower j ≠ base.lower j := by omega
      have hu : (box p.val).upper j ≠ base.upper j := by omega
      cases b <;> simp [outer, ambientColumnCollar, annularGridInterval, hl, hu]
    change ((S p).box q).lower j = _ ∧ ((S p).box q).upper j = _ at hNormal
    refine ⟨?_, h⟩
    rw [hNormal.1, hNormal.2, hGap]
    exact Int.ofNat_le.mpr hPadW
  · intro V hV
    have hApart : (U.carriers : Set (ArrayCarrier P)).PairwiseDisjoint (fun p => (outer p).finsetCells) :=
      fun p hp q hq hn => (hSep p q hp hq hn).disjoint_finsetCells (Int.natCast_nonneg _)
    obtain ⟨hDis, hShellPair, hCover⟩ := collar_cores_cover_puncture U.carriers V
      (fun p => (outer p).finsetCells) (fun p => (box p).finsetCells)
      (fun p hp => (hIn ⟨p, hp⟩).finsetCells_subset) hV hApart
    have hShell : finiteRegionCharge (periodPalette M)
        (U.carriers.biUnion (fun p => (outer p).finsetCells \ (box p).finsetCells)) = 0 := by
      unfold finiteRegionCharge
      rw [Finset.sum_biUnion hShellPair]
      exact Finset.sum_eq_zero fun p hp => (S ⟨p, hp⟩).charge
    change finiteRegionCharge (periodPalette M) (V \ U.carriers.biUnion (fun p => (box p).finsetCells)) = _
    rw [← hCover, finiteRegionCharge_union _ _ _ hDis, hShell, add_zero]

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_upperCapArrayCollars_four_p2mProof_eb6c8ebc406a := @ContinuousRectangleTilings.TwoAxisCondition.exists_upperCapArrayCollars_four_p2mProof_eb6c8ebc406a
