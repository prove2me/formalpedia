-- Prove2me | solution 1 for ContinuousRectangleTilings.realizedNativeCap_mixed_guards
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:51:10.288231+00:00
-- url     : https://prove2.me/submissions/a3d9d3b1-8a85-41ed-bb49-d3cc87522d13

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_bc.hex_bd.Def_RectangleTilingsBilateralInsetCapPartition
import Definitions.hex_1c.hex_f8.Def_RectangleTilingsCapReservedProducerGuards
import Definitions.hex_3d.hex_ef.Def_RectangleTilingsCapRelayNeighborhoods
import Definitions.hex_2e.hex_ce.Def_RectangleTilingsInsetCapProducerGuardReadback
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_dc.hex_02.Def_RectangleTilingsProducerWindowGeometry
import Definitions.hex_78.hex_f1.Def_RectangleTilingsCapLeadTopologyRegistry
import Definitions.hex_78.hex_10.Def_RectangleTilingsMixedProducerGuardAssembly
import Definitions.hex_a3.hex_58.Def_RectangleTilingsCapCornerReservedBand
import Definitions.hex_55.hex_fd.Def_RectangleTilingsBilateralInsetCapProducerGuards
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_9f.hex_b5.Def_RectangleTilingsRodPrivateColumns
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_94.hex_29.Def_RectangleTilingsPrivateCapProducerGeometry
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_12.hex_cd.Def_RectangleTilingsInsetLiteralCapPartition
import Definitions.hex_49.hex_1a.Def_RectangleTilingsInsetPhaseCapGrid
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_92.hex_63.Def_RectangleTilingsCapCornerLeadTail
import Definitions.hex_37.hex_0a.Def_RectangleTilingsCapWallTurnSliceShape
import Definitions.hex_35.hex_15.Def_RectangleTilingsCapCornerEscapePlacement
import Definitions.hex_4c.hex_33.Def_RectangleTilingsCapCornerEscapeChain

/-!
# Positive strips from a lower-dimensional tiling

A tiling of a transverse rectangle by the projected palette lifts
through any literal first-coordinate interval divisible by every
selected original first side.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings















theorem tailPrismBox_tailLatticeBox {n : ℕ} (a : ℤ) (L : ℕ)
    (B : HalfOpenLatticeBox (n + 1)) :
    tailPrismBox a L (tailLatticeBox B) = B.axisSlab 0 a (a + (L : ℤ)) := by
  apply HalfOpenLatticeBox.ext <;> funext j <;>
    refine Fin.cases ?_ (fun k => ?_) j <;>
    simp [tailPrismBox, tailLatticeBox, HalfOpenLatticeBox.axisSlab, Fin.succ_ne_zero]







end ContinuousRectangleTilings

/-! Every part of a cap relay stays in its own bounded corner neighborhood.
An uncovered corner gives a real transverse guard from active physical boxes. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



theorem nearSameCapCorner_separated_of_uncovered {A C D E : HalfOpenLatticeBox 2}
    (reach gap : ℤ)
    (hCorner : ∀ j, C.lower j = A.lower j ∨ C.upper j = A.upper j)
    (hC : ∀ j, C.lower j < C.upper j) (hE : ∀ j, E.lower j < E.upper j)
    (hD : NearSameCapCorner A C D reach)
    (hGuard : ∀ j, (E.lower j = A.lower j ∨ A.lower j + reach + gap ≤ E.lower j) ∧
      (E.upper j = A.upper j ∨ E.upper j + gap + reach ≤ A.upper j))
    (hNo : Disjoint C.finsetCells E.finsetCells) : D.SeparatedBy E gap := by
  by_contra hn
  let x : Site 2 := fun j => if C.lower j = A.lower j then A.lower j else A.upper j - 1
  have hX (j : Fin 2) :
      (C.lower j ≤ x j ∧ x j < C.upper j) ∧ E.lower j ≤ x j ∧ x j < E.upper j := by
    have hc := hC j
    have he := hE j
    have hd := hD j
    by_cases hSide : C.lower j = A.lower j
    · rw [if_pos hSide] at hd
      have hEdge : E.lower j = A.lower j := (hGuard j).1.resolve_right
        (fun hg => hn ⟨j, Or.inl (by omega)⟩)
      simp only [x, if_pos hSide]
      exact ⟨⟨hSide.le, hSide ▸ hc⟩, hEdge.le, hEdge ▸ he⟩
    · have hUp := (hCorner j).resolve_left hSide
      rw [if_neg hSide] at hd
      have hEdge : E.upper j = A.upper j := (hGuard j).2.resolve_right
        (fun hg => hn ⟨j, Or.inr (by omega)⟩)
      simp only [x, if_neg hSide]
      exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  exact Finset.disjoint_left.mp hNo ((C.mem_finsetCells_iff x).mpr fun j => (hX j).1)
    ((E.mem_finsetCells_iff x).mpr fun j => (hX j).2)





end ContinuousRectangleTilings

end

/-! Use the original two phase slices, with no extra source when a slice
has zero depth. The two actual corner catalogues remain distinct. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical





theorem phaseCapSide_box_eq_slab (A : HalfOpenLatticeBox 3) (lo hi : ℤ)
    (hLo : A.lower 0 ≤ lo) (hHi : hi ≤ A.upper 0) (upper : Bool) :
    inwardCapPrism (phaseCapSideCut lo hi upper) (phaseCapSideDepth A lo hi upper) (!upper) (tailLatticeBox A) =
      if upper then A.axisSlab 0 hi (A.upper 0) else A.axisSlab 0 (A.lower 0) lo := by
  have hL := Int.toNat_of_nonneg (sub_nonneg.mpr hLo)
  have hU := Int.toNat_of_nonneg (sub_nonneg.mpr hHi)
  cases upper
  · simp only [phaseCapSideCut, phaseCapSideDepth, inwardCapPrism, Bool.false_eq_true,
      Bool.not_false, if_false, if_true, tailPrismBox_tailLatticeBox, hL]
    congr 1 <;> omega
  · simp only [phaseCapSideCut, phaseCapSideDepth, inwardCapPrism, Bool.false_eq_true,
      Bool.not_true, if_false, if_true, tailPrismBox_tailLatticeBox, hU]
    congr 1 <;> omega





end ContinuousRectangleTilings

end

/-! Read the literal cap partition's corner geometry and active-clear
field directly into the native/cap guard package, including empty caps. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours
open scoped Classical

variable {ι : Type} {P : Finset (Box 3)} {A : HalfOpenLatticeBox 3} {B : HalfOpenLatticeBox 2}
  {I : Finset ι} {R : ι → HalfOpenLatticeBox 3} {phase : Site 2} {mesh : ℕ}
  {cut : ℤ} {capHeight : ℕ} {upper : Bool}







theorem InsetLiteralCapPartition.native_guard_alternative
    (S : InsetLiteralCapPartition P (tailLatticeBox A) B I R phase mesh cut capHeight upper)
    (C : ↥S.corners) (envelope : HalfOpenLatticeBox 2) (r : ι) (hr : r ∈ I) (hMesh : 0 < mesh)
    (reservedLo reservedHi reach bandReach normalMargin guard seedDepth : ℤ)
    (hCap : inwardCapPrism cut capHeight (!upper) (tailLatticeBox A) =
      if upper then A.axisSlab 0 cut (A.upper 0) else A.axisSlab 0 (A.lower 0) cut)
    (hNest : (R r).IsNestedIn A) (hPositive : ∀ j, (R r).lower j < (R r).upper j)
    (hNear : NearSameCapCorner (tailLatticeBox A) C.val envelope reach)
    (hLateralWalls : ∀ j : Fin 2,
      ((R r).lower j.succ = A.lower j.succ ∨ A.lower j.succ + reach + guard ≤ (R r).lower j.succ) ∧
      ((R r).upper j.succ = A.upper j.succ ∨ (R r).upper j.succ + guard + reach ≤ A.upper j.succ))
    (hNormalWalls :
      ((R r).lower 0 = A.lower 0 ∨ A.lower 0 + normalMargin ≤ (R r).lower 0) ∧
      ((R r).upper 0 = A.upper 0 ∨ (R r).upper 0 + normalMargin ≤ A.upper 0))
    (hNearBand : if upper then A.upper 0 - bandReach ≤ reservedLo else reservedHi ≤ A.lower 0 + bandReach)
    (hMargin : bandReach + guard + seedDepth ≤ normalMargin)
    (hShape : ((R r).upper 0 ≤ (inwardCapPrism cut capHeight (!upper) (tailLatticeBox A)).lower 0 ∨
        (inwardCapPrism cut capHeight (!upper) (tailLatticeBox A)).upper 0 ≤ (R r).lower 0) ∨
      (R r).lower 0 ≤ (inwardCapPrism cut capHeight (!upper) (tailLatticeBox A)).lower 0 ∧
        (inwardCapPrism cut capHeight (!upper) (tailLatticeBox A)).upper 0 ≤ (R r).upper 0) :
    envelope.SeparatedBy (tailLatticeBox (R r)) guard ∨
      reservedHi + guard + seedDepth ≤ (R r).lower 0 ∨
      (R r).upper 0 + guard + seedDepth ≤ reservedLo := by
  let cap := inwardCapPrism cut capHeight (!upper) (tailLatticeBox A)
  have hLo : cap.lower 0 = if upper then cut else A.lower 0 := by
    dsimp only [cap]
    rw [hCap]
    cases upper <;> simp [HalfOpenLatticeBox.axisSlab]
  have hHi : cap.upper 0 = if upper then A.upper 0 else cut := by
    dsimp only [cap]
    rw [hCap]
    cases upper <;> simp [HalfOpenLatticeBox.axisSlab]
  by_cases hActive : (R r).lower 0 ≤ cap.lower 0 ∧ cap.upper 0 ≤ (R r).upper 0
  · have hData := S.corner_data C.val C.property
    exact Or.inl (nearSameCapCorner_separated_of_uncovered reach guard (fun j => (hData.2.1 j).1)
      (fun j => sub_pos.mp ((Int.natCast_pos.mpr hMesh).trans_le (hData.2.1 j).2.1))
      (fun j => hPositive j.succ) hNear hLateralWalls (S.active_clear C.val C.property r hr hActive.1 hActive.2))
  · have hApart := hShape.resolve_right hActive
    dsimp only [cap] at hLo hHi hActive
    have hn := hNest 0
    have hp := hPositive 0
    cases upper
    · simp only [Bool.false_eq_true, if_false] at hLo hHi hNearBand
      have hLow : A.lower 0 + normalMargin ≤ (R r).lower 0 := by
        rcases hNormalWalls.1 with he | he
        · exfalso
          apply hActive
          rcases hApart with hd | hd
          · exfalso; omega
          · exact ⟨by omega, by omega⟩
        · exact he
      exact Or.inr (Or.inl (by omega))
    · simp only [if_true] at hLo hHi hNearBand
      have hUp : (R r).upper 0 + normalMargin ≤ A.upper 0 := by
        rcases hNormalWalls.2 with he | he
        · exfalso
          apply hActive
          rcases hApart with hd | hd
          · exact ⟨by omega, by omega⟩
          · exfalso; omega
        · exact he
      exact Or.inr (Or.inr (by omega))

end ContinuousRectangleTilings

end

/-! The complete cap producer, its normal lead, and its actual source
seed fit the reserved band. Opposite cap families can consequently be
separated by literal ordered bands, even at the same lateral corner. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours





theorem capEscapeTopologyCell_reserved_normal (C : HalfOpenLatticeBox 2) (q : Site 2)
    (cut z band : ℤ) (height wide lead outputHeight : ℕ) (upper lowerWall : Bool)
    (hStart : z = if upper then band + (lead : ℤ) + outputHeight else band)
    (hDirection : if upper then z + (height : ℤ) ≤ cut else cut ≤ z) :
    ∀ v, capReservedLower cut band upper ≤
      (capEscapeTopologyCell C q cut z height wide lead upper lowerWall v).lower 0 ∧
      (capEscapeTopologyCell C q cut z height wide lead upper lowerWall v).upper 0 ≤
        capReservedUpper cut band height lead outputHeight upper := by
  have hh : (0 : ℤ) ≤ height := Int.natCast_nonneg _
  have hl : (0 : ℤ) ≤ lead := Int.natCast_nonneg _
  have ho : (0 : ℤ) ≤ outputHeight := Int.natCast_nonneg _
  intro v
  fin_cases v <;> cases upper <;>
    simp [capReservedLower, capReservedUpper, capEscapeTopologyCell, capEscapeInitialColumn,
      capEscapeLeadTail, tailPrismBox, Nat.cast_add] at hStart hDirection ⊢ <;> omega

theorem capEscapeLeadTail_seed_reserved_normal
    {P : Finset (Box 3)} {M a K gap : ℕ}
    (q : Site 2) (W : HalfOpenLatticeBox 2) (cut z band : ℤ)
    (height wide lead outputHeight : ℕ) (upper : Bool)
    (hStart : z = if upper then band + (lead : ℤ) + outputHeight else band)
    (hDirection : if upper then z + (height : ℤ) ≤ cut else cut ≤ z)
    (hLead : a * M + gap ≤ lead) (hOutput : a * M + gap ≤ outputHeight)
    (X : ExteriorReceiver P M a K gap (capEscapeLeadTail q z height wide lead upper))
    (hRef : X.reflected = upper) :
    capReservedLower cut band upper ≤ (producerWindowSeed X W).lower 0 ∧
      (producerWindowSeed X W).upper 0 ≤ capReservedUpper cut band height lead outputHeight upper := by
  have hh : (0 : ℤ) ≤ height := Int.natCast_nonneg _
  have hd : (0 : ℤ) ≤ ((a * M + gap : ℕ) : ℤ) := Int.natCast_nonneg _
  have hl : ((a * M + gap : ℕ) : ℤ) ≤ lead := Int.ofNat_le.mpr hLead
  have ho : ((a * M + gap : ℕ) : ℤ) ≤ outputHeight := Int.ofNat_le.mpr hOutput
  cases upper <;>
    simp [capReservedLower, capReservedUpper, producerWindowSeed, hRef, capEscapeLeadTail,
      tailPrismBox, Nat.cast_add, Nat.cast_mul] at hStart hDirection ⊢ <;>
    push_cast at hd hl ho <;> omega



end ContinuousRectangleTilings

end

/-! The whole-stem registry keeps the actual near-corner envelope of
the positive relay. Literal envelope separation therefore protects all
derived wall-turn collars without bounding either long direction. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

theorem capEscapeTopologyCell_transverse_nested (C E : HalfOpenLatticeBox 2) (q : Site 2)
    (cut z : ℤ) (height wide lead : ℕ) (upper lowerWall : Bool)
    (hOriginal : ∀ v, (RodPrivateColumns.transverse
      (capEscapeLeadCell C q cut z height wide lead upper lowerWall v)).IsNestedIn E) :
    ∀ v, (RodPrivateColumns.transverse
      (capEscapeTopologyCell C q cut z height wide lead upper lowerWall v)).IsNestedIn E := by
  intro v
  fin_cases v
  · exact hOriginal 0
  · exact hOriginal 1
  · intro j
    fin_cases j
    · exact hOriginal 2 0
    · have hw : (0 : ℤ) ≤ wide := Int.natCast_nonneg _
      cases lowerWall
      · have h2 := hOriginal 2 1
        have h3 := hOriginal 3 1
        change E.lower 1 ≤ q 1 + (wide : ℤ) ∧ q 1 + (wide : ℤ) ≤ C.lower 1 ∧ C.lower 1 ≤ E.upper 1 at h2
        change E.lower 1 ≤ q 1 ∧ q 1 ≤ q 1 + (wide : ℤ) ∧ q 1 + (wide : ℤ) ≤ E.upper 1 at h3
        change E.lower 1 ≤ q 1 ∧ q 1 ≤ C.lower 1 ∧ C.lower 1 ≤ E.upper 1
        exact ⟨h3.1, by omega, h2.2.2⟩
      · have h2 := hOriginal 2 1
        have h3 := hOriginal 3 1
        change E.lower 1 ≤ C.upper 1 ∧ C.upper 1 ≤ q 1 ∧ q 1 ≤ E.upper 1 at h2
        change E.lower 1 ≤ q 1 ∧ q 1 ≤ q 1 + (wide : ℤ) ∧ q 1 + (wide : ℤ) ≤ E.upper 1 at h3
        change E.lower 1 ≤ C.upper 1 ∧ C.upper 1 ≤ q 1 + (wide : ℤ) ∧ q 1 + (wide : ℤ) ≤ E.upper 1
        exact ⟨h2.1, by omega, h3.2.2⟩
  · exact hOriginal 3

theorem separatedBy_of_transverse_envelopes (R S : HalfOpenLatticeBox 3)
    (E F : HalfOpenLatticeBox 2) (gap : ℤ)
    (hR : (RodPrivateColumns.transverse R).IsNestedIn E)
    (hS : (RodPrivateColumns.transverse S).IsNestedIn F) (hSep : E.SeparatedBy F gap) :
    R.SeparatedBy S gap := by
  obtain ⟨j, h⟩ := hSep
  have hr := hR j
  have hs := hS j
  refine ⟨j.succ, ?_⟩
  change E.lower j ≤ R.lower j.succ ∧ R.lower j.succ ≤ R.upper j.succ ∧ R.upper j.succ ≤ E.upper j at hr
  change F.lower j ≤ S.lower j.succ ∧ S.lower j.succ ≤ S.upper j.succ ∧ S.upper j.succ ≤ F.upper j at hs
  rcases h with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

end ContinuousRectangleTilings

end

/-! Full native host growth bounds imply source-seed growth bounds.
Actual original physical separation then supplies every native guard
needed by the second selected collector. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace ContinuousRectangleTilings

theorem producerWindowSeed_endpoint_expansion
    {P : Finset (Box 3)} {M a K gap : ℕ} (physical E : HalfOpenLatticeBox 3)
    (W : HalfOpenLatticeBox 2) (expansion : ℤ)
    (X : ExteriorReceiver P M a K gap E) (hE : E.lower 0 ≤ E.upper 0)
    (hW : W.IsNestedIn (RodPrivateColumns.transverse E))
    (hGrow : ∀ j, physical.lower j - E.lower j ≤ expansion ∧ E.upper j - physical.upper j ≤ expansion) :
    ∀ j, physical.lower j - (producerWindowSeed X W).lower j ≤ expansion + ((a * M + gap : ℕ) : ℤ) ∧
      (producerWindowSeed X W).upper j - physical.upper j ≤ expansion + ((a * M + gap : ℕ) : ℤ) := by
  have hd : (0 : ℤ) ≤ ((a * M + gap : ℕ) : ℤ) := Int.natCast_nonneg _
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · have hg := hGrow 0
    cases hr : X.reflected <;>
      simp [producerWindowSeed, hr, tailPrismBox, Nat.cast_add, Nat.cast_mul] <;>
      push_cast at hd <;> omega
  · have hg := hGrow k.succ
    have hw := hW k
    change E.lower k.succ ≤ W.lower k ∧ W.lower k ≤ W.upper k ∧ W.upper k ≤ E.upper k.succ at hw
    change _ - W.lower k ≤ _ ∧ W.upper k - _ ≤ _
    omega



end ContinuousRectangleTilings

end

/-! A native prism inactive in a cap may share that cap's lateral corner.
The complete native/cap guard therefore permits either a literal lateral
envelope gap or a normal gap from the whole reserved cap interval. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

theorem producerWindowSeed_normal_bounds
    {P : Finset (Box 3)} {M a K gap : ℕ} (E : HalfOpenLatticeBox 3) (W : HalfOpenLatticeBox 2)
    (X : ExteriorReceiver P M a K gap E) (hE : E.lower 0 ≤ E.upper 0)
    (hW : W.IsNestedIn (RodPrivateColumns.transverse E)) :
    E.lower 0 - ((a * M + gap : ℕ) : ℤ) ≤ (producerWindowSeed X W).lower 0 ∧
      (producerWindowSeed X W).upper 0 ≤ E.upper 0 + ((a * M + gap : ℕ) : ℤ) := by
  have h := producerWindowSeed_endpoint_expansion E E W 0 X hE hW (fun _ => ⟨by simp, by simp⟩) 0
  constructor <;> omega

theorem capNative_lateral_or_normal_guard_matrix {κ τ : Type}
    (native nativeSeed : κ → HalfOpenLatticeBox 3) (depth : κ → ℤ)
    (capSeed : τ → HalfOpenLatticeBox 3) (capCell : τ → Fin 4 → HalfOpenLatticeBox 3)
    (envelope : τ → HalfOpenLatticeBox 2) (capLower capUpper : τ → ℤ) (guard : ℤ)
    (hDepth : ∀ i, 0 ≤ depth i)
    (hNativeSeed : ∀ i, (RodPrivateColumns.transverse (nativeSeed i)).IsNestedIn (RodPrivateColumns.transverse (native i)))
    (hNativeNormal : ∀ i, (native i).lower 0 - depth i ≤ (nativeSeed i).lower 0 ∧
      (nativeSeed i).upper 0 ≤ (native i).upper 0 + depth i)
    (hCapSeed : ∀ i, (RodPrivateColumns.transverse (capSeed i)).IsNestedIn (envelope i))
    (hCapSeedNormal : ∀ i, capLower i ≤ (capSeed i).lower 0 ∧ (capSeed i).upper 0 ≤ capUpper i)
    (hCapCell : ∀ i v, (RodPrivateColumns.transverse (capCell i v)).IsNestedIn (envelope i))
    (hCapCellNormal : ∀ i v, capLower i ≤ (capCell i v).lower 0 ∧ (capCell i v).upper 0 ≤ capUpper i)
    (hApart : ∀ i j,
      (envelope i).SeparatedBy (RodPrivateColumns.transverse (native j)) guard ∨
      capUpper i + guard + depth j ≤ (native j).lower 0 ∨
      (native j).upper 0 + guard + depth j ≤ capLower i) :
    ∀ i j,
      (nativeSeed i).SeparatedBy (capSeed j) guard ∧
      (∀ v, (nativeSeed i).SeparatedBy (capCell j v) guard) ∧
      (capSeed j).SeparatedBy (native i) guard ∧
      (∀ v, (native i).SeparatedBy (capCell j v) guard) := by
  have hGuarded (i : κ) (j : τ) (U V : HalfOpenLatticeBox 3)
      (hU : (RodPrivateColumns.transverse U).IsNestedIn (RodPrivateColumns.transverse (native i)))
      (hUN : (native i).lower 0 - depth i ≤ U.lower 0 ∧ U.upper 0 ≤ (native i).upper 0 + depth i)
      (hV : (RodPrivateColumns.transverse V).IsNestedIn (envelope j))
      (hVN : capLower j ≤ V.lower 0 ∧ V.upper 0 ≤ capUpper j) : U.SeparatedBy V guard := by
    rcases hApart j i with hL | hN | hN
    · exact separatedBy_of_transverse_envelopes U V _ _ guard hU hV hL.symm
    · exact ⟨0, Or.inr (by omega)⟩
    · exact ⟨0, Or.inl (by omega)⟩
  intro i j
  have hN : (RodPrivateColumns.transverse (native i)).IsNestedIn (RodPrivateColumns.transverse (native i)) := by
    intro k
    have hs := hNativeSeed i k
    exact ⟨le_rfl, hs.1.trans (hs.2.1.trans hs.2.2), le_rfl⟩
  have hNN : (native i).lower 0 - depth i ≤ (native i).lower 0 ∧
      (native i).upper 0 ≤ (native i).upper 0 + depth i := by
    have hd := hDepth i
    constructor <;> omega
  exact ⟨hGuarded i j _ _ (hNativeSeed i) (hNativeNormal i) (hCapSeed j) (hCapSeedNormal j),
    fun v => hGuarded i j _ _ (hNativeSeed i) (hNativeNormal i) (hCapCell j v) (hCapCellNormal j v),
    (hGuarded i j _ _ hN hNN (hCapSeed j) (hCapSeedNormal j)).symm,
    fun v => hGuarded i j _ _ hN hNN (hCapCell j v) (hCapCellNormal j v)⟩

end ContinuousRectangleTilings

end

/-! Combine actual native host growth and the active-clear fields of
the two real cap partitions into the four mixed collector guard fields. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes
open scoped Classical

variable {ι κ : Type} {P : Finset (Box 3)} {A : HalfOpenLatticeBox 3} {B : HalfOpenLatticeBox 2}
  {I : Finset ι} {R : ι → HalfOpenLatticeBox 3} {phase : Site 2} {mesh : ℕ} {lo hi : ℤ}
  (L : InsetLiteralCapPartition P (tailLatticeBox A) B I R phase mesh lo (phaseCapSideDepth A lo hi false) false)
  (U : InsetLiteralCapPartition P (tailLatticeBox A) B I R phase mesh hi (phaseCapSideDepth A lo hi true) true)

local notation "CapIndex" => InsetCapProducerIndex L U
local notation "corner" => insetCapProducerCorner L U
local notation "upperAt" => insetCapProducerUpper L U
local notation "cutAt" => insetCapProducerCut L U

theorem realizedNativeCap_mixed_guards_p2mProof_2d25a63037c2 {M a capK capGap : ℕ}
    (native physical : κ → HalfOpenLatticeBox 3) (nativeWindow : κ → HalfOpenLatticeBox 2)
    (nativeK nativeGap : κ → ℕ) (nativeX : ∀ i, ExteriorReceiver P M a (nativeK i) (nativeGap i) (native i))
    (nativeEntry : κ → ι) (hEntry : ∀ i, nativeEntry i ∈ I ∧ R (nativeEntry i) = native i)
    (q : CapIndex → Site 2) (band : CapIndex → ℤ) (envelope : CapIndex → HalfOpenLatticeBox 2)
    (height wide lead outputHeight guard : ℕ) (lowerBand upperBand : EventInterval)
    (reach bandReach normalMargin growth rim : ℤ) (seedDepth : ℕ)
    (capX : ∀ i, ExteriorReceiver P M a capK capGap
      (capEscapeLeadTail (q i) (capEscapeTurnStart (band i) lead outputHeight (upperAt i)) height wide lead (upperAt i)))
    (hLo : A.lower 0 ≤ lo) (hHi : hi ≤ A.upper 0) (hMesh : 0 < mesh)
    (hLower : lo ≤ lowerBand.lower) (hUpper : upperBand.upper ≤ hi)
    (hBand : ∀ i, if upperAt i then
      upperBand.lower ≤ band i ∧ band i + ((height + lead + outputHeight : ℕ) : ℤ) ≤ upperBand.upper
      else lowerBand.lower ≤ band i ∧ band i + ((height + lead + outputHeight : ℕ) : ℤ) ≤ lowerBand.upper)
    (hBandReach : lowerBand.upper ≤ A.lower 0 + bandReach ∧ A.upper 0 - bandReach ≤ upperBand.lower)
    (hNative : ∀ i, (physical i).IsNestedIn (native i) ∧ (native i).IsNestedIn A)
    (hPositive : ∀ i j, (native i).lower j < (native i).upper j)
    (hNativeWindow : ∀ i, (nativeWindow i).IsNestedIn (tailLatticeBox (native i)))
    (hGrow : ∀ i, (physical i).lower 0 - (native i).lower 0 ≤ growth ∧
      (native i).upper 0 - (physical i).upper 0 ≤ growth)
    (hPhysicalWalls : ∀ i,
      ((physical i).lower 0 = A.lower 0 ∨ A.lower 0 + growth + normalMargin ≤ (physical i).lower 0) ∧
      ((physical i).upper 0 = A.upper 0 ∨ (physical i).upper 0 + growth + normalMargin ≤ A.upper 0))
    (hLateralWalls : ∀ i (j : Fin 2),
      ((native i).lower j.succ = A.lower j.succ ∨ rim ≤ (native i).lower j.succ - A.lower j.succ) ∧
      ((native i).upper j.succ = A.upper j.succ ∨ rim ≤ A.upper j.succ - (native i).upper j.succ))
    (hRim : reach + (guard : ℤ) ≤ rim) (hMargin : bandReach + (guard : ℤ) + (seedDepth : ℤ) ≤ normalMargin)
    (hDepth : ∀ i, a * M + nativeGap i ≤ seedDepth)
    (hNear : ∀ i, NearSameCapCorner (tailLatticeBox A) (corner i) (envelope i) reach)
    (hCapRef : ∀ i, (capX i).reflected = upperAt i)
    (hEnvelope : ∀ i v, (tailLatticeBox (capEscapeLeadCell (corner i) (q i) (cutAt i)
      (capEscapeTurnStart (band i) lead outputHeight (upperAt i)) height wide lead (upperAt i)
      (decide ((corner i).lower 1 = A.lower 2)) v)).IsNestedIn (envelope i))
    (hLead : a * M + capGap ≤ lead) (hOutput : a * M + capGap ≤ outputHeight)
    (hShape : ∀ b : Bool, ∀ r ∈ I,
      let cap := inwardCapPrism (phaseCapSideCut lo hi b) (phaseCapSideDepth A lo hi b) (!b) (tailLatticeBox A)
      ((R r).upper 0 ≤ cap.lower 0 ∨ cap.upper 0 ≤ (R r).lower 0) ∨
        (R r).lower 0 ≤ cap.lower 0 ∧ cap.upper 0 ≤ (R r).upper 0) :
    let z := fun i => capEscapeTurnStart (band i) lead outputHeight (upperAt i)
    let cell := fun i => capEscapeTopologyCell (corner i) (q i) (cutAt i) (z i) height wide lead (upperAt i)
      (decide ((corner i).lower 1 = A.lower 2))
    let nativeSeed := fun i => producerWindowSeed (nativeX i) (nativeWindow i)
    let capSeed := fun i => producerWindowSeed (capX i) (square wide (q i))
    ∀ i j,
      (nativeSeed i).SeparatedBy (capSeed j) (guard : ℤ) ∧
      (∀ v, (nativeSeed i).SeparatedBy (cell j v) (guard : ℤ)) ∧
      (capSeed j).SeparatedBy (native i) (guard : ℤ) ∧
      (∀ v, (native i).SeparatedBy (cell j v) (guard : ℤ)) := by
  intro z cell nativeSeed capSeed
  have hDirection (i : CapIndex) : if upperAt i then z i + (height : ℤ) ≤ cutAt i else cutAt i ≤ z i := by
    cases i with
    | inl i =>
      have hb := hBand (.inl i)
      change lowerBand.lower ≤ band (.inl i) ∧ _ at hb
      change lo ≤ band (.inl i)
      omega
    | inr i =>
      have hb := hBand (.inr i)
      change upperBand.lower ≤ band (.inr i) ∧ _ at hb
      change band (.inr i) + (lead : ℤ) + outputHeight + height ≤ hi
      push_cast at hb
      omega
  let capLower := fun i => capReservedLower (cutAt i) (band i) (upperAt i)
  let capUpper := fun i => capReservedUpper (cutAt i) (band i) height lead outputHeight (upperAt i)
  have hNWall (i : κ) :
      ((native i).lower 0 = A.lower 0 ∨ A.lower 0 + normalMargin ≤ (native i).lower 0) ∧
      ((native i).upper 0 = A.upper 0 ∨ (native i).upper 0 + normalMargin ≤ A.upper 0) := by
    have hg := hGrow i
    have hn := hNative i
    constructor
    · rcases (hPhysicalWalls i).1 with h | h
      · exact Or.inl (by have hs := hn.1 0; have ht := hn.2 0; omega)
      · exact Or.inr (by omega)
    · rcases (hPhysicalWalls i).2 with h | h
      · exact Or.inl (by have hs := hn.1 0; have ht := hn.2 0; omega)
      · exact Or.inr (by omega)
  have hLWall (i : κ) (j : Fin 2) :
      ((native i).lower j.succ = A.lower j.succ ∨ A.lower j.succ + reach + (guard : ℤ) ≤ (native i).lower j.succ) ∧
      ((native i).upper j.succ = A.upper j.succ ∨ (native i).upper j.succ + (guard : ℤ) + reach ≤ A.upper j.succ) := by
    constructor
    · exact ((hLateralWalls i j).1).imp id (fun h => by omega)
    · exact ((hLateralWalls i j).2).imp id (fun h => by omega)
  have hAlt (c : CapIndex) (n : κ) : (envelope c).SeparatedBy (RodPrivateColumns.transverse (native n)) (guard : ℤ) ∨
      capUpper c + (guard : ℤ) + ((a * M + nativeGap n : ℕ) : ℤ) ≤ (native n).lower 0 ∨
      (native n).upper 0 + (guard : ℤ) + ((a * M + nativeGap n : ℕ) : ℤ) ≤ capLower c := by
    have hd : ((a * M + nativeGap n : ℕ) : ℤ) ≤ seedDepth := Int.ofNat_le.mpr (hDepth n)
    have hm : bandReach + (guard : ℤ) + ((a * M + nativeGap n : ℕ) : ℤ) ≤ normalMargin := by omega
    have hCapEq := phaseCapSide_box_eq_slab A lo hi hLo hHi
    cases c with
    | inl c =>
      have hb := hBand (.inl c)
      change lowerBand.lower ≤ band (.inl c) ∧ _ at hb
      have hnb : capUpper (.inl c) ≤ A.lower 0 + bandReach := by
        dsimp only [capUpper, insetCapProducerUpper, insetCapProducerCut, Sum.elim_inl, capReservedUpper]
        push_cast at hb
        omega
      have h := L.native_guard_alternative c (envelope (.inl c)) (nativeEntry n) (hEntry n).1 hMesh
        (capLower (.inl c)) (capUpper (.inl c)) reach bandReach normalMargin (guard : ℤ)
        ((a * M + nativeGap n : ℕ) : ℤ) (hCapEq false)
        (by rw [(hEntry n).2]; exact (hNative n).2)
        (by rw [(hEntry n).2]; exact hPositive n) (hNear (.inl c))
        (by rw [(hEntry n).2]; exact hLWall n) (by rw [(hEntry n).2]; exact hNWall n)
        hnb hm (hShape false (nativeEntry n) (hEntry n).1)
      simpa only [(hEntry n).2] using h
    | inr c =>
      have hb := hBand (.inr c)
      change upperBand.lower ≤ band (.inr c) ∧ _ at hb
      have hnb : A.upper 0 - bandReach ≤ capLower (.inr c) := by
        dsimp only [capLower, insetCapProducerUpper, insetCapProducerCut, Sum.elim_inr, capReservedLower]
        omega
      have h := U.native_guard_alternative c (envelope (.inr c)) (nativeEntry n) (hEntry n).1 hMesh
        (capLower (.inr c)) (capUpper (.inr c)) reach bandReach normalMargin (guard : ℤ)
        ((a * M + nativeGap n : ℕ) : ℤ) (hCapEq true)
        (by rw [(hEntry n).2]; exact (hNative n).2)
        (by rw [(hEntry n).2]; exact hPositive n) (hNear (.inr c))
        (by rw [(hEntry n).2]; exact hLWall n) (by rw [(hEntry n).2]; exact hNWall n)
        hnb hm (hShape true (nativeEntry n) (hEntry n).1)
      simpa only [(hEntry n).2] using h
  exact capNative_lateral_or_normal_guard_matrix native nativeSeed (fun i => ((a * M + nativeGap i : ℕ) : ℤ))
    capSeed cell envelope capLower capUpper (guard : ℤ) (fun _ => Int.natCast_nonneg _) hNativeWindow
    (fun i => producerWindowSeed_normal_bounds (native i) (nativeWindow i) (nativeX i) (hPositive i 0).le (hNativeWindow i))
    (fun i => hEnvelope i 3)
    (fun i => capEscapeLeadTail_seed_reserved_normal (q i) (square wide (q i)) (cutAt i) (z i) (band i)
      height wide lead outputHeight (upperAt i) rfl (hDirection i) hLead hOutput (capX i) (hCapRef i))
    (fun i => capEscapeTopologyCell_transverse_nested (corner i) (envelope i) (q i) (cutAt i) (z i)
      height wide lead (upperAt i) (decide ((corner i).lower 1 = A.lower 2)) (hEnvelope i))
    (fun i => capEscapeTopologyCell_reserved_normal (corner i) (q i) (cutAt i) (z i) (band i)
      height wide lead outputHeight (upperAt i) (decide ((corner i).lower 1 = A.lower 2)) rfl (hDirection i)) hAlt

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.realizedNativeCap_mixed_guards_p2mProof_2d25a63037c2 := @ContinuousRectangleTilings.realizedNativeCap_mixed_guards_p2mProof_2d25a63037c2
