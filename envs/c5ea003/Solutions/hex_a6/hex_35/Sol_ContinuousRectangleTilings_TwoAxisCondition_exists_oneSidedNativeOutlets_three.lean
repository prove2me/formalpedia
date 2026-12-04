-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_oneSidedNativeOutlets_three
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T11:50:03.39043+00:00
-- url     : https://prove2.me/submissions/0a2fb41f-89cd-4e5c-b063-f3f003cbe170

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
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_7a.hex_bd.Def_RectangleTilingsFinitePhysicalWindowOutlet
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_ff.hex_74.Def_RectangleTilingsPhaseWrapperRestore
import Definitions.hex_75.hex_52.Def_RectangleTilingsPhaseStationaryCells
import Definitions.hex_20.hex_f5.Def_RectangleTilingsSelectedWrapperPhaseSlices
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_bd.hex_60.Def_RectangleTilingsPrivateWrapperPlacement
import Definitions.hex_b1.hex_bf.Def_RectangleTilingsTerminalEscapeExterior
import Definitions.hex_3b.hex_fd.Def_RectangleTilingsWholeFingerPositiveOutlets
import Definitions.hex_d5.hex_51.Def_RectangleTilingsTerminalEscapePartition
import Definitions.hex_b9.hex_67.Def_RectangleTilingsTerminalEscapes
import Definitions.hex_4f.hex_c3.Def_RectangleTilingsTerminalEscapeConnectivity
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_03.hex_7b.Def_RectangleTilingsFiniteChargeCatalogue
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Theorems.hex_7c.hex_24.Thm_ContinuousRectangleTilings_TerminalEscapePartition_exists_local_prism_chart_of_live_fat
import Theorems.hex_5c.hex_4d.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positiveFinitePhysicalWindowOutlet_disjointFarLayer_three

/-! Literal exterior rays for the boundary-attached three-box escape. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings.TerminalEscapes







theorem hull_contains (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) :
    cells a T q y ⊆ (hull a T q y).finsetCells := by
  intro u hu
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hu
  have hh := ((piece a T q y k).mem_finsetCells_iff u).mp hk
  rw [HalfOpenLatticeBox.mem_finsetCells_iff]
  intro j
  fin_cases k <;> fin_cases j
  · exact ⟨(min_le_left _ _).trans (hh 0).1, (hh 0).2.trans_le (le_max_left _ _)⟩
  · have h0 := (hh 1).1
    have h1 := (hh 1).2
    change min (T.lower 1) y ≤ u 1 at h0
    change u 1 < max (T.upper 1) (y + a) at h1
    change min (min (T.lower 1) (q 1)) y ≤ u 1 ∧ u 1 < max (max (T.upper 1) (q 1 + a)) (y + a)
    constructor
    · exact (min_le_min (min_le_left _ _) le_rfl).trans h0
    · exact h1.trans_le (max_le_max (le_max_left _ _) le_rfl)
  · exact hh 0
  · have hl := min_le_right (min (T.lower 1) (q 1)) y
    have hu := le_max_right (max (T.upper 1) (q 1 + a)) (y + a)
    have h0 := (hh 1).1
    have h1 := (hh 1).2
    change y ≤ u 1 at h0
    change u 1 < y + a at h1
    exact ⟨hl.trans h0, h1.trans_le hu⟩
  · exact ⟨(min_le_right _ _).trans (hh 0).1, (hh 0).2.trans_le (le_max_right _ _)⟩
  · have h0 := (hh 1).1
    have h1 := (hh 1).2
    change min (q 1) y ≤ u 1 at h0
    change u 1 < max (q 1) y + a at h1
    rw [← max_add_add_right] at h1
    change min (min (T.lower 1) (q 1)) y ≤ u 1 ∧ u 1 < max (max (T.upper 1) (q 1 + a)) (y + a)
    exact ⟨(min_le_min (min_le_right _ _) le_rfl).trans h0,
      h1.trans_le (max_le_max (le_max_right _ _) le_rfl)⟩







































end ContinuousRectangleTilings.TerminalEscapes

end

/-! Internal physical holes inherit legal chart clearance from selected rooms. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

theorem ExteriorFatChart.closedFace_of_ambient {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) (hFat : 0 < fat) (ambient : HalfOpenLatticeBox 3)
    (hInside : region ⊆ ambient.finsetCells) (v : Fin A.count) (axis : Fin 3) (upper : Bool)
    (hFace : if upper then (A.cell v).upper axis = ambient.upper axis
      else (A.cell v).lower axis = ambient.lower axis) : A.closedFace v axis upper := by
  intro w _
  have hPos (j : Fin 3) : (A.cell w).lower j < (A.cell w).upper j := by have hh := A.width w j; omega
  have hb := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hPos ((A.cell_subset w).trans hInside) axis
  have hp := hPos axis
  cases upper <;> simp only [Bool.false_eq_true, if_false, if_true] at hFace ⊢ <;> intro he <;> omega

theorem ExteriorFatChart.holeClear_of_ambient_margins {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) (hFat : 0 < fat) (ambient : HalfOpenLatticeBox 3)
    (hInside : region ⊆ ambient.finsetCells) (clearance : ℕ) (v : Fin A.count) (H : HalfOpenLatticeBox 3)
    (hLower : ∀ j, (H.lower j = (A.cell v).lower j ∧ (A.cell v).lower j = ambient.lower j) ∨
      (clearance : ℤ) ≤ H.lower j - (A.cell v).lower j)
    (hUpper : ∀ j, (H.upper j = (A.cell v).upper j ∧ (A.cell v).upper j = ambient.upper j) ∨
      (clearance : ℤ) ≤ (A.cell v).upper j - H.upper j) : A.HoleClear clearance v H := by
  intro j
  constructor
  · rcases hLower j with ⟨he, hB⟩ | hg
    · exact Or.inl ⟨he, A.closedFace_of_ambient hFat ambient hInside v j false hB⟩
    · exact Or.inr hg
  · rcases hUpper j with ⟨he, hB⟩ | hg
    · exact Or.inl ⟨he, A.closedFace_of_ambient hFat ambient hInside v j true hB⟩
    · exact Or.inr hg





end ContinuousRectangleTilings

end

/-! A positive outlet from a marked tall cell while all other chart apertures stay fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings



theorem HalfOpenLatticeBox.disjoint_farLayerBox (R : HalfOpenLatticeBox 3)
    (i : Fin 3) (reflected : Bool) (height : ℕ) : Disjoint R.finsetCells (R.farLayerBox i reflected height).finsetCells := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hr := (R.mem_finsetCells_iff x).mp hx i
  have hc := ((R.farLayerBox i reflected height).mem_finsetCells_iff x).mp hy i
  cases reflected <;> simp at hc <;> omega



attribute [local irreducible] boundedChargeSumCatalogue boxChargeCatalogueThree





end ContinuousRectangleTilings

end

/-! Positive outlets retaining a fixed finite family of whole physical holes. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

attribute [local irreducible] boundedChargeSumCatalogue boxChargeCatalogueThree





theorem TwoAxisCondition.exists_positiveFinitePhysicalWindowOutlet_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
      ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ N oldCount oldBound : ℕ, ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ gap height : ℕ, clear ≤ gap → a * M + gap ≤ height →
      ∀ {U : Finset (Site 3)} (R : HalfOpenLatticeBox 3) (A : ExteriorFatChart fat U)
        (oldMark sourceMark : Fin A.count) (oldN : ℕ) (old : Fin oldN → HalfOpenLatticeBox 3)
        (source : HalfOpenLatticeBox 3) (i : Fin 3) (reflected : Bool),
      oldMark ≠ sourceMark → oldN ≤ oldCount → A.count ≤ N → U ⊆ R.finsetCells →
      (∀ p, (old p).IsNestedIn (A.cell oldMark)) →
      (∀ p j, (minimum : ℤ) ≤ (old p).upper j - (old p).lower j ∧
        (old p).upper j - (old p).lower j ≤ (oldBound : ℤ)) →
      (∀ p, A.HoleClear clear oldMark (old p)) →
      Pairwise (fun p q => (old p).SeparatedBy (old q) (clear : ℤ)) →
      (A.cell sourceMark).IsNestedIn R → source.IsNestedIn (A.cell sourceMark) →
      (if reflected then source.lower i = R.lower i else source.upper i = R.upper i) →
      ((a * M + gap : ℕ) : ℤ) ≤ source.upper i - source.lower i →
      (∀ j ≠ i, 2 * ((a * M + gap : ℕ) : ℤ) + 2 * (gap : ℤ) +
        ((K * (a * M + M + gap) : ℕ) : ℤ) ≤ source.upper j - source.lower j) →
      ∃ X : ExteriorReceiver P M a K gap R,
        X.source = source ∧ X.axis = i ∧ X.reflected = reflected ∧ X.height = height ∧
        (∀ j ≠ i, source.lower j ≤ X.frame.frame.box.lower j ∧ X.frame.frame.box.upper j ≤ source.upper j) ∧
        FiniteRegionTiling P ((U \ (Finset.univ.biUnion fun p => (old p).finsetCells)) ∪ X.output) ∧
        finiteRegionCharge P X.output = -finiteRegionCharge P (U \ (Finset.univ.biUnion fun p => (old p).finsetCells)) := by
  obtain ⟨D, hD, fill⟩ := hP.exists_positiveFinitePhysicalWindowOutlet_disjointFarLayer_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMin, fun a ha haM N oldCount oldBound => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClear, fill⟩ := fill a ha haM N oldCount oldBound
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro gap height hGap hHeight U R A head tail n old source i direction hMark hCount hN hSub
  exact fill gap height hGap hHeight R A head tail n old source i direction
    hMark hCount hN ((R.disjoint_farLayerBox i direction height).mono_left hSub)

end ContinuousRectangleTilings

end

/-! Native prism charts need no padding into the incoming producer.
Their normal faces are closed because every local escape cell has the
same literal normal interval. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes TerminalEscapePartition

theorem exists_nativePrismChart
    (mesh : ℕ+) (T : HalfOpenLatticeBox 2) (q : Site 2) (y start : ℤ) (height : ℕ)
    (hHeight : (mesh : ℕ) ≤ height) (hFat : ∀ j, (mesh : ℤ) ≤ T.upper j - T.lower j)
    (hClear : T.upper 0 + (mesh : ℤ) ≤ q 0 ∨ q 0 + (mesh : ℤ) + mesh ≤ T.lower 0)
    (hLive : ∀ v ∈ live mesh T q y, ∀ j,
      (mesh : ℤ) ≤ (primitive mesh T q y v).upper j - (primitive mesh T q y v).lower j) :
    ∃ A : ExteriorFatChart mesh (tailPrismCells start height (cells mesh T q y)),
      ∃ source target : Fin A.count, A.count ≤ 7 ∧
        A.cell source = tailPrismBox start height T ∧
        A.cell target = tailPrismBox start height (square mesh q) ∧ source ≠ target := by
  obtain ⟨n, C, adj, src, dst, hN, hSrc, hDst, hCover, hDisjoint, hWidth, _, hPaths, hFace, _⟩ :=
    exists_local_prism_chart_of_live_fat mesh mesh.pos T q y start height hHeight hFat hClear hLive
  let A : ExteriorFatChart mesh (tailPrismCells start height (cells mesh T q y)) :=
    ⟨n, C, src, hCover, hDisjoint, hWidth, fun v => (hPaths v).mono (fun u v h => hFace u v h)⟩
  refine ⟨A, src, dst, hN, hSrc, hDst, ?_⟩
  intro he
  have hEq := hSrc.symm.trans ((congrArg C he).trans hDst)
  have hl := congrArg (fun B : HalfOpenLatticeBox 3 => B.lower 1) hEq
  have hu := congrArg (fun B : HalfOpenLatticeBox 3 => B.upper 1) hEq
  change T.lower 0 = q 0 at hl
  change T.upper 0 = q 0 + (mesh : ℤ) at hu
  have hm := Int.natCast_pos.mpr mesh.pos
  rcases hClear with hc | hc <;> omega

theorem ExteriorFatChart.holeClear_in_sourcePrism
    {fat : ℤ} {U : Finset (Site 3)} (A : ExteriorFatChart fat U) (hFat : 0 < fat)
    (enclosure source old : HalfOpenLatticeBox 3) (mark : Fin A.count)
    (hInside : U ⊆ enclosure.finsetCells) (hCell : A.cell mark = source)
    (hNormal : source.lower 0 = enclosure.lower 0 ∧ source.upper 0 = enclosure.upper 0)
    (clear : ℕ)
    (hLower : old.lower 0 = source.lower 0 ∨ (clear : ℤ) ≤ old.lower 0 - source.lower 0)
    (hUpper : old.upper 0 = source.upper 0 ∨ (clear : ℤ) ≤ source.upper 0 - old.upper 0)
    (hLateral : ∀ j ≠ 0, (clear : ℤ) ≤ old.lower j - source.lower j ∧
      (clear : ℤ) ≤ source.upper j - old.upper j) : A.HoleClear clear mark old := by
  apply A.holeClear_of_ambient_margins hFat enclosure hInside clear mark old
  · intro j
    rw [hCell]
    by_cases hj : j = 0
    · subst j
      exact hLower.imp (fun he => ⟨he, hNormal.1⟩) id
    · exact Or.inr (hLateral j hj).1
  · intro j
    rw [hCell]
    by_cases hj : j = 0
    · subst j
      exact hUpper.imp (fun he => ⟨he, hNormal.2⟩) id
    · exact Or.inr (hLateral j hj).2

end ContinuousRectangleTilings

end

/-! An actual grouped cap inventory enters a native branch at its literal
producer face. The branch never requires padding into that producer. -/

set_option autoImplicit false
set_option maxHeartbeats 5800000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes TerminalEscapePartition

theorem TwoAxisCondition.exists_oneSidedNativeOutlets_three_p2mProof_9fd93dea17a3
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ oldCount oldBound : ℕ, ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ (packetGap packetHeight : ℕ) (mesh : ℕ+),
      clear ≤ packetGap → a * M + packetGap ≤ packetHeight → fat ≤ mesh →
      2 * (a * M + packetGap) + 2 * packetGap + K * (a * M + M + packetGap) ≤ mesh →
      ∀ (T : HalfOpenLatticeBox 2) (q : Site 2) (y start : ℤ) (height : ℕ),
      (mesh : ℕ) ≤ height → (∀ j, (mesh : ℤ) ≤ T.upper j - T.lower j) →
      (T.upper 0 + (mesh : ℤ) ≤ q 0 ∨ q 0 + (mesh : ℤ) + mesh ≤ T.lower 0) →
      (∀ v ∈ live mesh T q y, ∀ j,
        (mesh : ℤ) ≤ (primitive mesh T q y v).upper j - (primitive mesh T q y v).lower j) →
      ∀ (oldN : ℕ) (old : Fin oldN → HalfOpenLatticeBox 3), oldN ≤ oldCount →
      (∀ p, (old p).IsNestedIn (tailPrismBox start height T)) →
      (∀ p j, (minimum : ℤ) ≤ (old p).upper j - (old p).lower j ∧
        (old p).upper j - (old p).lower j ≤ (oldBound : ℤ)) →
      (∀ p, (old p).lower 0 = start ∨ (clear : ℤ) ≤ (old p).lower 0 - start) →
      (∀ p, (old p).upper 0 = start + (height : ℤ) ∨ (clear : ℤ) ≤ start + (height : ℤ) - (old p).upper 0) →
      (∀ p j, (clear : ℤ) ≤ (old p).lower j.succ - T.lower j ∧
        (clear : ℤ) ≤ T.upper j - (old p).upper j.succ) →
      Pairwise (fun p r => (old p).SeparatedBy (old r) (clear : ℤ)) →
      ∀ reflected : Bool,
      ∃ X : ExteriorReceiver P M a K packetGap (tailPrismBox start height (hull mesh T q y)),
        X.source = tailPrismBox start height (square mesh q) ∧ X.axis = 0 ∧ X.reflected = reflected ∧
        X.height = packetHeight ∧
        (∀ j : Fin 2, q j ≤ X.frame.frame.box.lower j.succ ∧ X.frame.frame.box.upper j.succ ≤ q j + (mesh : ℤ)) ∧
        FiniteRegionTiling P ((tailPrismCells start height (cells mesh T q y) \
          Finset.univ.biUnion (fun p => (old p).finsetCells)) ∪ X.output) ∧
        finiteRegionCharge P X.output = -finiteRegionCharge P
          (tailPrismCells start height (cells mesh T q y) \ Finset.univ.biUnion (fun p => (old p).finsetCells)) := by
  classical
  obtain ⟨D, hD, init⟩ := hP.exists_positiveFinitePhysicalWindowOutlet_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMinimum, init⟩ := init M hM hDM
  refine ⟨minimum, hMinimum, fun a ha haM oldCount oldBound => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClear, init⟩ := init a ha haM 7 oldCount oldBound
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro packetGap packetHeight mesh hPacketGap hPacketHeight hFatMesh hWidthMesh
    T q y start height hHeight hTFat hClearSource hLive oldN old hCount hNested hOldWidth
    hOldLower hOldUpper hLateral hOldSep reflected
  obtain ⟨A₀, src, dst, hA, hSrc, hDst, hNe⟩ := exists_nativePrismChart mesh T q y start height
    hHeight hTFat hClearSource hLive
  let U := tailPrismCells start height (cells mesh T q y)
  let E := tailPrismBox start height (hull mesh T q y)
  let source := tailPrismBox start height T
  let A := A₀.lowerFat fat (Int.ofNat_le.mpr hFatMesh)
  have hUE : U ⊆ E.finsetCells := by
    intro u hu
    obtain ⟨hl, hh, hp⟩ := (mem_tailPrismCells _ _ _ u).mp hu
    rw [show E = tailPrismBox start height (hull mesh T q y) from rfl, ← tailPrismCells_box]
    exact (mem_tailPrismCells _ _ _ u).mpr ⟨hl, hh, hull_contains mesh T q y hp⟩
  have hOldClear (p : Fin oldN) : A.HoleClear clear src (old p) := by
    apply A.holeClear_in_sourcePrism (Int.natCast_pos.mpr hFat) E source (old p) src hUE hSrc
      ⟨rfl, rfl⟩ clear (hOldLower p) (hOldUpper p)
    intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · exact hLateral p 0
    · exact hLateral p 1
  have hPos (j : Fin 3) : (A.cell dst).lower j < (A.cell dst).upper j := by
    have hw := A.width dst j
    have hf := Int.natCast_pos.mpr hFat
    omega
  have hTarget : (A.cell dst).IsNestedIn E := by
    have hb := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hPos ((A.cell_subset dst).trans hUE)
    exact fun j => ⟨(hb j).1, (hPos j).le, (hb j).2⟩
  have hFace : if reflected then (A.cell dst).lower 0 = E.lower 0 else (A.cell dst).upper 0 = E.upper 0 := by
    change if reflected then (A₀.cell dst).lower 0 = E.lower 0 else (A₀.cell dst).upper 0 = E.upper 0
    rw [hDst]
    cases reflected <;> rfl
  have hDepth : ((a * M + packetGap : ℕ) : ℤ) ≤ (A.cell dst).upper 0 - (A.cell dst).lower 0 := by
    have hm := Int.ofNat_le.mpr hWidthMesh
    have hh := Int.ofNat_le.mpr hHeight
    change _ ≤ (A₀.cell dst).upper 0 - (A₀.cell dst).lower 0
    rw [hDst]
    change _ ≤ start + (height : ℤ) - start
    push_cast at hm
    omega
  have hWidth (j : Fin 3) (hj : j ≠ 0) :
      2 * ((a * M + packetGap : ℕ) : ℤ) + 2 * (packetGap : ℤ) +
        ((K * (a * M + M + packetGap) : ℕ) : ℤ) ≤ (A.cell dst).upper j - (A.cell dst).lower j := by
    change _ ≤ (A₀.cell dst).upper j - (A₀.cell dst).lower j
    rw [hDst]
    have hm := Int.ofNat_le.mpr hWidthMesh
    push_cast at hm
    fin_cases j
    · exact (hj rfl).elim
    · change _ ≤ q 0 + (mesh : ℤ) - q 0
      omega
    · change _ ≤ q 1 + (mesh : ℤ) - q 1
      omega
  obtain ⟨X, hSource, hAxis, hReflected, hOutputHeight, hFrame, hPositive, hCharge⟩ :=
    init packetGap packetHeight hPacketGap hPacketHeight E A src dst oldN old (A.cell dst) 0 reflected
      hNe hCount hA hUE (fun p => by change (old p).IsNestedIn (A₀.cell src); rw [hSrc]; exact hNested p)
      hOldWidth hOldClear hOldSep hTarget (fun j => ⟨le_rfl, (hPos j).le, le_rfl⟩) hFace hDepth hWidth
  refine ⟨X, hSource.trans hDst, hAxis, hReflected, hOutputHeight, ?_, hPositive, hCharge⟩
  intro j
  have hh := hFrame j.succ (Fin.succ_ne_zero j)
  change (A₀.cell dst).lower j.succ ≤ X.frame.frame.box.lower j.succ ∧
    X.frame.frame.box.upper j.succ ≤ (A₀.cell dst).upper j.succ at hh
  rw [hDst] at hh
  exact hh

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_oneSidedNativeOutlets_three_p2mProof_9fd93dea17a3 := @ContinuousRectangleTilings.TwoAxisCondition.exists_oneSidedNativeOutlets_three_p2mProof_9fd93dea17a3
