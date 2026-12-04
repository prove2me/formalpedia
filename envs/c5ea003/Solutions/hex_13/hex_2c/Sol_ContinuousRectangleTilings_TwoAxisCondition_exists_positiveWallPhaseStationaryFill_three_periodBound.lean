-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_positiveWallPhaseStationaryFill_three_periodBound
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:07:25.453549+00:00
-- url     : https://prove2.me/submissions/fa470eb0-4cbc-48fd-88a9-fa0d7bb40c89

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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_38.hex_f0.Def_RectangleTilingsProtectedFixedOutsideArrayMachine
import Definitions.hex_62.hex_22.Def_RectangleTilingsSelectedArrayUpdates
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_34.hex_be.Def_RectangleTilingsArrayStripTiming
import Definitions.hex_a1.hex_2d.Def_RectangleTilingsOutsideArrayEndpoints
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_9d.hex_e2.Def_RectangleTilingsSpatialArrayStages
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_86.hex_5d.Def_RectangleTilingsWallPhaseStationaryEnclosure
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_df.hex_b8.Def_RectangleTilingsOrdinaryStationaryEnclosures
import Definitions.hex_f7.hex_4c.Def_RectangleTilingsCommonAtlasCuts
import Definitions.hex_3a.hex_98.Def_RectangleTilingsRetainedEnclosureAtlas
import Definitions.hex_0b.hex_b3.Def_RectangleTilingsWallPhaseAtlas
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Theorems.hex_e4.hex_ce.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positiveStationaryAtlas_three_periodBound

/-! Exact raw physical punctures under enclosure and wrapper attachment. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem protected_enclosure_partition {d : ℕ} {ι : Type*}
    (B W : Finset (Site d)) (I : Finset ι) (E R : ι → Finset (Site d))
    (hES : ∀ r ∈ I, E r ⊆ B \ W) (hRE : ∀ r ∈ I, R r ⊆ E r)
    (hPair : (I : Set ι).PairwiseDisjoint E) :
    (B \ (W ∪ I.biUnion E)) ∪ (I.biUnion fun r => E r \ R r) = B \ (W ∪ I.biUnion R) := by
  classical
  ext u
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨huB, hNo⟩ := Finset.mem_sdiff.mp h
      refine Finset.mem_sdiff.mpr ⟨huB, ?_⟩
      intro hu
      rcases Finset.mem_union.mp hu with hu | hu
      · exact hNo (Finset.mem_union_left _ hu)
      · obtain ⟨r, hr, hu⟩ := Finset.mem_biUnion.mp hu
        exact hNo (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr, hRE r hr hu⟩))
    · obtain ⟨r, hr, huRegion⟩ := Finset.mem_biUnion.mp h
      obtain ⟨huE, huR⟩ := Finset.mem_sdiff.mp huRegion
      have huBW := Finset.mem_sdiff.mp (hES r hr huE)
      refine Finset.mem_sdiff.mpr ⟨huBW.1, ?_⟩
      intro hu
      rcases Finset.mem_union.mp hu with hu | hu
      · exact huBW.2 hu
      · obtain ⟨t, ht, hut⟩ := Finset.mem_biUnion.mp hu
        by_cases he : r = t
        · subst t
          exact huR hut
        · exact Finset.disjoint_left.mp (hPair hr ht he) huE (hRE t ht hut)
  · intro h
    obtain ⟨huB, hNo⟩ := Finset.mem_sdiff.mp h
    by_cases he : u ∈ I.biUnion E
    · obtain ⟨r, hr, huE⟩ := Finset.mem_biUnion.mp he
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_sdiff.mpr
        ⟨huE, fun huR => hNo (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr, huR⟩))⟩⟩
    · apply Finset.mem_union_left
      exact Finset.mem_sdiff.mpr ⟨huB, fun hu => (Finset.mem_union.mp hu).elim
        (fun huW => hNo (Finset.mem_union_left _ huW)) he⟩

theorem protected_enclosure_parts_disjoint {d : ℕ} {ι : Type*}
    (B W : Finset (Site d)) (I : Finset ι) (E R : ι → Finset (Site d)) :
    Disjoint (B \ (W ∪ I.biUnion E)) (I.biUnion fun r => E r \ R r) := by
  classical
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨r, hr, hv⟩ := Finset.mem_biUnion.mp hv
  exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨r, hr, (Finset.mem_sdiff.mp hv).1⟩))





end ContinuousRectangleTilings

end

/-! The array and movie charges do not see the temporary long-run reserves. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

namespace ScheduledRunPacket

variable {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4} {movie normal : Fin 4}
variable {M bottom top expansion minSide maxPorts : ℕ} {band : EventInterval}







end ScheduledRunPacket

/-- Removing any separated family of projected-neutral temporary
reserves preserves the exact charge of the physical projected slice. -/
theorem finiteRegionCharge_sdiff_neutral_reserves {d : ℕ} {P : Finset (Box d)}
    {ι : Type*} (U : Finset (Site d)) (I : Finset ι) (reserve : ι → Finset (Site d))
    (hSub : ∀ p ∈ I, reserve p ⊆ U) (hPair : (I : Set ι).PairwiseDisjoint reserve)
    (hCharge : ∀ p ∈ I, finiteRegionCharge P (reserve p) = 0) :
    finiteRegionCharge P (U \ I.biUnion reserve) = finiteRegionCharge P U := by
  have hU : I.biUnion reserve ⊆ U := Finset.biUnion_subset.mpr hSub
  have hZ : finiteRegionCharge P (I.biUnion reserve) = 0 := by
    unfold finiteRegionCharge
    rw [Finset.sum_biUnion hPair]
    exact Finset.sum_eq_zero hCharge
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ hU, hZ, sub_zero]

end ContinuousRectangleTilings

end

/-! Restore neutral temporary walls and hold the original parked lanes. -/

set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

/-- Original stationary neutral rods and the machine room can share
one asymmetric wall-phase atlas. All resulting collars are restored
positively, and the original bounded-hole coordinates stay unchanged. -/
theorem TwoAxisCondition.exists_positiveWallPhaseStationaryFill_three_periodBound_p2mProof_159649cd1fa6
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ minimum ≤ (M : ℕ) ∧
    ∀ longCount oldCount oldBound : ℕ,
    ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
    ∀ {V ι : Type} [Fintype V] (B : HalfOpenLatticeBox 3) (raw : V → HalfOpenLatticeBox 3)
      (I : Finset ι) (old : ι → HalfOpenLatticeBox 3) (_phase : Site 3) (mesh reach bound : ℕ),
    let grow := max (4 * mesh) (reach + 2 * mesh)
    let physical := I.biUnion fun p => (old p).finsetCells
    let lanes := Finset.univ.biUnion fun q => (raw q).finsetCells
    Fintype.card V ≤ longCount → I.card ≤ oldCount →
    max minimum (max fat clearance) ≤ mesh → (M : ℕ) ∣ mesh → bound + minimum ≤ reach →
    fat ≤ reach → 2 * fat + (M : ℕ) ≤ mesh →
    (∀ j, 2 * (reach : ℤ) + 4 * (mesh : ℤ) + (fat : ℤ) ≤ B.upper j - B.lower j) →
    (∀ j, (oldBound : ℤ) + 8 * (mesh : ℤ) < B.upper j - B.lower j) →
    (∀ p, (raw p).IsNestedIn B) →
    (∀ p j, (minimum : ℤ) ≤ (raw p).upper j - (raw p).lower j) →
    (∀ p j, ((raw p).lower j = B.lower j ∨ (minimum : ℤ) ≤ (raw p).lower j - B.lower j) ∧
      ((raw p).upper j = B.upper j ∨ (minimum : ℤ) ≤ B.upper j - (raw p).upper j)) →
    (∀ p, ∃ own helper : Fin 3, helper ≠ own ∧
      (∀ j ≠ own, (raw p).upper j - (raw p).lower j ≤ (bound : ℤ)) ∧
      ((raw p).lower helper = B.lower helper ∨ 4 * (mesh : ℤ) ≤ (raw p).lower helper - B.lower helper) ∧
      ((raw p).upper helper = B.upper helper ∨ 4 * (mesh : ℤ) ≤ B.upper helper - (raw p).upper helper)) →
    (∀ j, (bound : ℤ) + 2 * (grow : ℤ) < B.upper j - B.lower j) →
    (Pairwise fun p q => (raw p).SeparatedBy (raw q) (2 * (grow : ℤ) + 1)) →
    (∀ p, finiteRegionCharge Q (raw p).finsetCells = 0) →
    (∀ p ∈ I, (old p).IsNestedIn B) →
    (∀ p ∈ I, ∀ j, (minimum : ℤ) ≤ (old p).upper j - (old p).lower j ∧
      (old p).upper j - (old p).lower j ≤ (oldBound : ℤ)) →
    (∀ p ∈ I, ∀ j, ((old p).lower j = B.lower j ∨ (clearance : ℤ) ≤ (old p).lower j - B.lower j) ∧
      ((old p).upper j = B.upper j ∨ (clearance : ℤ) ≤ B.upper j - (old p).upper j)) →
    ((I : Set ι).Pairwise fun p q => (old p).SeparatedBy (old q) (8 * (mesh : ℤ) + 1)) →
    (∀ p ∈ I, ∀ q, (old p).SeparatedBy (raw q) (4 * (mesh : ℤ) + (grow : ℤ) + 1)) →
    finiteRegionCharge Q (B.finsetCells \ physical) = 0 →
    FiniteRegionTiling Q (B.finsetCells \ (physical ∪ lanes)) := by
  obtain ⟨D, hD, atlas⟩ := hQ.exists_positiveStationaryAtlas_three_periodBound
  obtain ⟨threshold, hThreshold, build⟩ := hQ.exists_wallPhaseStationaryEnclosure_three
  let periodThreshold := max D threshold
  refine ⟨periodThreshold, hD.trans_le (le_max_left _ _), ?_⟩
  intro M hM hPeriodThreshold
  obtain ⟨oldMinimum, _, hOldMinimum, atlas⟩ := atlas M hM ((le_max_left _ _).trans hPeriodThreshold)
  let minimum := max threshold oldMinimum
  have h₀ : threshold ≤ minimum := le_max_left _ _
  have h₁ : oldMinimum ≤ minimum := le_max_right _ _
  refine ⟨minimum, hThreshold.trans_le h₀, max_le ((le_max_right _ _).trans hPeriodThreshold) hOldMinimum,
    fun longCount oldCount oldBound => ?_⟩
  obtain ⟨fat, clearance, hFat, hClear, fill⟩ := atlas longCount oldCount oldBound
  refine ⟨fat, clearance, hFat, hClear, ?_⟩
  intro V ι _ B raw I old phase mesh reach bound grow physical lanes hN hCount hMesh hMeshM
    hReach hReachFat hCapacity hWallWide hWide hRawNest hRawSize hRawWall hAxes hRoom hRawPair hRawCharge
    hOldNest hOldSize hOldWall hOldPair hOldClear hZero
  have hMF : max fat clearance ≤ mesh := (le_max_right _ _).trans hMesh
  have hTF : threshold ≤ mesh := h₀.trans ((le_max_left _ _).trans hMesh)
  have hMeshPos := hThreshold.trans_le hTF
  have hFatMesh : fat ≤ mesh := (le_max_left _ _).trans hMF
  obtain ⟨A⟩ := exists_wallPhaseAtlas B phase mesh M fat reach hMeshPos M.pos hCapacity hReachFat hWallWide
  have select (p : V) : ∃ E, (raw p).IsNestedIn E ∧ E.IsNestedIn B ∧
      ProjectedRodExterior.NonspanningTwo B E ∧
      (∀ j, A.Cut j (E.lower j) ∧ A.Cut j (E.upper j)) ∧
      (∀ j, (raw p).lower j - E.lower j ≤ (grow : ℤ) ∧ E.upper j - (raw p).upper j ≤ (grow : ℤ)) ∧
      FiniteRegionTiling Q (E.finsetCells \ (raw p).finsetCells) := by
    obtain ⟨own, helper, hOther, hShort, hLow, hHigh⟩ := hAxes p
    obtain ⟨E, hIn, hOut, hSpan, hCut, hStep, _, ht⟩ :=
      build A hM (raw p) bound own helper hOther hTF hFatMesh hMeshM
        ((Nat.add_le_add_left h₀ bound).trans hReach) (hRawNest p)
        (fun j => (Int.ofNat_le.mpr h₀).trans (hRawSize p j))
        (fun j => ((hRawWall p j).1).imp_right ((Int.ofNat_le.mpr h₀).trans ·))
        (fun j => ((hRawWall p j).2).imp_right ((Int.ofNat_le.mpr h₀).trans ·))
        hShort (fun j _ => hRoom j) hLow hHigh (hRawCharge p)
    exact ⟨E, hIn, hOut, hSpan, hCut, hStep, ht⟩
  choose E hIn hOut hSpan hCuts hStep hTile using select
  have hPos (p : V) (j : Fin 3) : (E p).lower j < (E p).upper j := by
    have h := (hIn p) j
    have hp := (Int.natCast_pos.mpr (hThreshold.trans_le h₀)).trans_le (hRawSize p j)
    omega
  have hPair : Pairwise fun p q => (E p).SeparatedBy (E q) 1 := by
    intro p q hne
    have hs : (raw p).SeparatedBy (raw q) ((1 : ℤ) + grow + grow) := by
      rw [show (1 : ℤ) + grow + grow = 2 * (grow : ℤ) + 1 by omega]
      exact hRawPair hne
    exact HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions hs (hStep p) (hStep q)
  have hAway (p : ι) (hp : p ∈ I) (q : V) : (old p).SeparatedBy (E q) (4 * (mesh : ℤ) + 1) := by
    obtain ⟨j, h | h⟩ := hOldClear p hp q
    · exact ⟨j, Or.inl (by have h' := (hStep q j).1; omega)⟩
    · exact ⟨j, Or.inr (by have h' := (hStep q j).2; omega)⟩
  have hES (p : V) : (E p).finsetCells ⊆ B.finsetCells \ physical := by
    intro u hu
    refine Finset.mem_sdiff.mpr ⟨(hOut p).finsetCells_subset hu, ?_⟩
    intro hv
    obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.mp hv
    have h := (hAway q hq p).disjoint_finsetCells (by have := Int.natCast_nonneg mesh; omega)
    exact Finset.disjoint_left.mp h hv hu
  have hEPair : (↑(Finset.univ : Finset V) : Set V).PairwiseDisjoint (fun p => (E p).finsetCells) :=
    fun _ _ _ _ hn => (hPair hn).disjoint_finsetCells (by norm_num)
  have hEZero (p : V) : finiteRegionCharge Q (E p).finsetCells = 0 := by
    have he := (hTile p).charge_eq_zero
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ (hIn p).finsetCells_subset, hRawCharge p, sub_zero] at he
    exact he
  let omitted := Finset.univ.biUnion fun p => (E p).finsetCells
  have hNewZero : finiteRegionCharge Q (B.finsetCells \ (omitted ∪ physical)) = 0 := by
    have he : B.finsetCells \ (omitted ∪ physical) = (B.finsetCells \ physical) \ omitted := by
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    rw [he]
    exact (finiteRegionCharge_sdiff_neutral_reserves _ Finset.univ (fun p => (E p).finsetCells)
      (fun p _ => hES p) hEPair (fun p _ => hEZero p)).trans hZero
  have hFill := fill B E I old phase mesh hN hCount hMF hWide (StationaryAtlasCuts.of_wall_phases A hFatMesh hCuts)
    hOut hPos hSpan hPair hOldNest
    (fun p hp j => ⟨(Int.ofNat_le.mpr h₁).trans (hOldSize p hp j).1, (hOldSize p hp j).2⟩)
    hOldWall hOldPair hAway hNewZero
  rw [show omitted ∪ physical = physical ∪ omitted by exact Finset.union_comm _ _] at hFill
  have hShell := FiniteRegionTiling.biUnion Finset.univ (fun p => (E p).finsetCells \ (raw p).finsetCells)
    (fun p hp q hq hn => (hEPair hp hq hn).mono Finset.sdiff_subset Finset.sdiff_subset)
    (fun p _ => hTile p)
  have hBoth := hFill.union hShell (protected_enclosure_parts_disjoint B.finsetCells physical Finset.univ
    (fun p => (E p).finsetCells) (fun p => (raw p).finsetCells))
  rwa [protected_enclosure_partition B.finsetCells physical Finset.univ (fun p => (E p).finsetCells)
    (fun p => (raw p).finsetCells) (fun p _ => hES p) (fun p _ => (hIn p).finsetCells_subset) hEPair] at hBoth



namespace ProjectedArray.PositiveArrayStage



end ProjectedArray.PositiveArrayStage
end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_positiveWallPhaseStationaryFill_three_periodBound_p2mProof_159649cd1fa6 := @ContinuousRectangleTilings.TwoAxisCondition.exists_positiveWallPhaseStationaryFill_three_periodBound_p2mProof_159649cd1fa6
