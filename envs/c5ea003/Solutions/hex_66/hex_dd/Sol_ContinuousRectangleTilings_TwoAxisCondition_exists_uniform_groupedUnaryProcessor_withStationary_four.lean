-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_groupedUnaryProcessor_withStationary_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:26:50.474629+00:00
-- url     : https://prove2.me/submissions/90c6b927-cd25-4c46-8956-d5b0b0da2bb4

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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_62.hex_23.Def_RectangleTilingsActualSpineRestoreGroupedPhysical
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_d5.hex_90.Def_RectangleTilingsPhaseAxisRotation
import Definitions.hex_23.hex_f4.Def_RectangleTilingsNativePhaseSliceReadback
import Definitions.hex_22.hex_91.Def_RectangleTilingsConstructedUnaryParkingSlot
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_79.hex_99.Def_RectangleTilingsReindexFiniteCharge
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_ad.hex_2d.Def_RectangleTilingsLiteralGroupedPhaseSolver
import Definitions.hex_b6.hex_cd.Def_RectangleTilingsPhaseMovieFirstProjection
import Definitions.hex_18.hex_5b.Def_RectangleTilingsUniformSingleMovePhase
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_1a.hex_bd.Def_RectangleTilingsProjectedGroupedSourceGuards
import Definitions.hex_8f.hex_f5.Def_RectangleTilingsActualGroupedBlockData
import Definitions.hex_16.hex_06.Def_RectangleTilingsSingleMovePhase
import Definitions.hex_05.hex_40.Def_RectangleTilingsPrivateWrapperForeignExterior
import Definitions.hex_2b.hex_19.Def_RectangleTilingsSelectedLiteralPhaseWindow
import Definitions.hex_fa.hex_a2.Def_RectangleTilingsUnaryParkingOrder
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_bc.hex_bd.Def_RectangleTilingsBilateralInsetCapPartition
import Definitions.hex_94.hex_ad.Def_RectangleTilingsUnaryPhaseForeignRegistry
import Definitions.hex_75.hex_69.Def_RectangleTilingsPositiveSelectedMixedSpine
import Definitions.hex_af.hex_ac.Def_RectangleTilingsUniformProjectedPhaseSpine
import Definitions.hex_4c.hex_78.Def_RectangleTilingsUniformFourPhaseSpine
import Definitions.hex_16.hex_99.Def_RectangleTilingsPaletteBoundaryGaps
import Definitions.hex_e6.hex_9f.Def_RectangleTilingsProjectedPhaseInputs
import Definitions.hex_b7.hex_18.Def_RectangleTilingsReindexFiniteTiling
import Definitions.hex_1a.hex_48.Def_RectangleTilingsProjectedPhasePaletteFamily
import Definitions.hex_ba.hex_8a.Def_RectangleTilingsUniformPeriods
import Definitions.hex_94.hex_d1.Def_RectangleTilingsTwoWindowGridPhase
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_65.hex_b8.Def_RectangleTilingsReindex
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_6c.hex_b6.Def_RectangleTilingsPrismConnectivity
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Theorems.hex_2c.hex_1b.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_uniformProjectedPhaseSpine_three
import Theorems.hex_3d.hex_20.Thm_ContinuousRectangleTilings_projectedPhaseInputs_of_unaryForeign
import Theorems.hex_4f.hex_3a.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_uniformReservedUnaryParkingSlot_withStationary_four
import Theorems.hex_f4.hex_48.Thm_ContinuousRectangleTilings_nativeFirst_phaseSlice_to_moviePrisms

/-! Reorder coordinates of a literal finite tiling and its geometry. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

variable {m n : ℕ}









theorem reindexRegion_sdiff (e : Fin m ≃ Fin n) (U V : Finset (Site n)) :
    reindexRegion e (U \ V) = reindexRegion e U \ reindexRegion e V := by
  ext u
  simp only [mem_reindexRegion, Finset.mem_sdiff]

theorem TwoAxisCondition.reindexPalette {P : Finset (Box n)} (hP : TwoAxisCondition P) (e : Fin m ≃ Fin n) :
    TwoAxisCondition (ContinuousRectangleTilings.reindexPalette e P) := by
  intro i j hij p q hp hq
  obtain ⟨R, hR, hi, hj⟩ := hP (e i) (e j) (fun h => hij (e.injective h)) p q hp hq
  exact ⟨reindexBox e R, Finset.mem_map.mpr ⟨R, hR, rfl⟩, hi, hj⟩



theorem AnchoredBox.reindex_finsetCells {P : Finset (Box n)} (A : AnchoredBox P) (e : Fin m ≃ Fin n) :
    (A.reindex e).finsetCells = reindexRegion e A.finsetCells := by
  ext u
  rw [mem_reindexRegion, AnchoredBox.mem_finsetCells_iff, AnchoredBox.mem_finsetCells_iff,
    AnchoredBox.mem_cells_iff_bounds, AnchoredBox.mem_cells_iff_bounds]
  constructor
  · intro h i
    simpa [AnchoredBox.reindex, reindexBox] using h (e.symm i)
  · intro h i
    simpa [AnchoredBox.reindex, reindexBox] using h (e i)

/-- The ambient permutation is applied to the entire palette together
with the sites, so the new partition still uses only its specified tiles. -/
theorem FiniteRegionTiling.reindex {P : Finset (Box n)} {U : Finset (Site n)}
    (h : FiniteRegionTiling P U) (e : Fin m ≃ Fin n) :
    FiniteRegionTiling (reindexPalette e P) (reindexRegion e U) := by
  classical
  obtain ⟨T, hSep, rfl⟩ := h
  let S := T.image (fun A => A.reindex e)
  refine ⟨S, ?_, ?_⟩
  · intro A hA B hB hNe
    obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hB
    change Disjoint (A'.reindex e).finsetCells (B'.reindex e).finsetCells
    rw [A'.reindex_finsetCells, B'.reindex_finsetCells]
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp (hSep hA' hB' (fun h => hNe (by rw [h])))
      ((mem_reindexRegion _ _ _).mp hu) ((mem_reindexRegion _ _ _).mp hv)
  · ext u
    rw [mem_reindexRegion]
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨A, hA, hU⟩
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
      exact ⟨B, hB, (mem_reindexRegion _ _ _).mp (B.reindex_finsetCells e ▸ hU)⟩
    · rintro ⟨B, hB, hU⟩
      exact ⟨B.reindex e, Finset.mem_image_of_mem _ hB,
        (B.reindex_finsetCells e).symm ▸ (mem_reindexRegion _ _ _).mpr hU⟩







end ContinuousRectangleTilings

end

/-! Exact region charge is equivariant under ambient axis permutations. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

variable {m n : ℕ}













theorem reindexChargeMap_finiteRegion (e : Fin m ≃ Fin n) (P : Finset (Box n)) (U : Finset (Site n)) :
    reindexChargeMap e P (finiteRegionCharge P U) =
      finiteRegionCharge (reindexPalette e P) (reindexRegion e U) := by
  unfold finiteRegionCharge reindexRegion
  simp only [map_sum, Finset.sum_map, reindexChargeMap_monomial, Equiv.toEmbedding_apply]
  rfl

theorem finiteRegionCharge_reindex_zero_iff (e : Fin m ≃ Fin n) (P : Finset (Box n)) (U : Finset (Site n)) :
    finiteRegionCharge (reindexPalette e P) (reindexRegion e U) = 0 ↔ finiteRegionCharge P U = 0 := by
  constructor
  · intro h
    have hz := congrArg (reindexChargeMap e.symm (reindexPalette e P)) h
    have hh : finiteRegionCharge (reindexPalette e.symm (reindexPalette e P)) U = 0 := by
      simpa only [reindexChargeMap_finiteRegion, map_zero, reindexRegion_symm_reindex] using hz
    exact (congrArg (fun R : Finset (Box n) => finiteRegionCharge R U = 0)
      (reindexPalette_symm_reindex e P)) ▸ hh
  · intro h
    rw [← reindexChargeMap_finiteRegion, h, map_zero]

end ContinuousRectangleTilings

end

/-! Move any base axis to the distinguished normal of the cap charts. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

variable {m n : ℕ}

theorem reindexRegion_union (e : Fin m ≃ Fin n) (U V : Finset (Site n)) :
    reindexRegion e (U ∪ V) = reindexRegion e U ∪ reindexRegion e V := by
  ext u
  simp only [mem_reindexRegion, Finset.mem_union]



theorem HalfOpenLatticeBox.reindex_axisSlab (B : HalfOpenLatticeBox n) (e : Fin m ≃ Fin n)
    (i : Fin n) (lo hi : ℤ) :
    (B.axisSlab i lo hi).reindex e = (B.reindex e).axisSlab (e.symm i) lo hi := by
  apply HalfOpenLatticeBox.ext <;> funext j
  all_goals
    by_cases h : j = e.symm i
    · subst j
      have he : e (e.symm i) = i := e.apply_symm_apply i
      simp only [HalfOpenLatticeBox.axisSlab, HalfOpenLatticeBox.reindex, Function.update_self]
      first
      | change Function.update B.lower i lo (e (e.symm i)) = lo
      | change Function.update B.upper i hi (e (e.symm i)) = hi
      rw [he, Function.update_self]
    · have h' : e j ≠ i := fun he => h (e.injective (he.trans (e.apply_symm_apply i).symm))
      simp [HalfOpenLatticeBox.axisSlab, HalfOpenLatticeBox.reindex, Function.update_of_ne h, Function.update_of_ne h']

theorem HalfOpenLatticeBox.IsNestedIn.reindex {A B : HalfOpenLatticeBox n}
    (h : A.IsNestedIn B) (e : Fin m ≃ Fin n) :
    (A.reindex e).IsNestedIn (B.reindex e) := fun j => h (e j)

theorem HalfOpenLatticeBox.SeparatedBy.reindex {A B : HalfOpenLatticeBox n} {g : ℤ}
    (h : A.SeparatedBy B g) (e : Fin m ≃ Fin n) :
    (A.reindex e).SeparatedBy (B.reindex e) g := by
  obtain ⟨j, hJ⟩ := h
  refine ⟨e.symm j, ?_⟩
  simpa [HalfOpenLatticeBox.reindex] using hJ

theorem phaseCaps_reindex (e : Fin 3 ≃ Fin 3) (B : HalfOpenLatticeBox 3) (i : Fin 3) (lo hi : ℤ) :
    reindexRegion e (phaseCapCells B i lo hi) = phaseCapCells (B.reindex e) (e.symm i) lo hi := by
  unfold phaseCapCells
  rw [reindexRegion_union, ← HalfOpenLatticeBox.reindex_finsetCells, ← HalfOpenLatticeBox.reindex_finsetCells,
    B.reindex_axisSlab, B.reindex_axisSlab]
  have hl : (B.reindex e).lower (e.symm i) = B.lower i := by simp [HalfOpenLatticeBox.reindex]
  have hu : (B.reindex e).upper (e.symm i) = B.upper i := by simp [HalfOpenLatticeBox.reindex]
  rw [hl, hu]



end ContinuousRectangleTilings

end

/-! One simultaneous lane choice is reused by every chronological
batch. No previously parked lane is moved when a later batch is born. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical







namespace FixedRunParking

variable {ι κ : Type} {M : ℕ+} {movie : Fin 4} {ambient : HalfOpenLatticeBox 3}
    {I : Finset ι} {source : ι → PeriodicMovieClip M movie} {J : Finset κ}
    {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ}











theorem parked_width (R : FixedRunParking M movie ambient I source J obstacle gap margin)
    (p : ι) (j : Fin 3) :
    (R.parked p).footprint.upper j - (R.parked p).footprint.lower j =
      (source p).footprint.upper j - (source p).footprint.lower j := by
  change R.shift p j + (source p).footprint.upper j - (R.shift p j + (source p).footprint.lower j) = _
  ring





end FixedRunParking
end ContinuousRectangleTilings

end

/-!
# Global medium separation of actual packet-owner fragments

Different requests use the proved sparse private palette geometry; boxes
of one request use its retained internal lane guard. Clipping to any owner
preserves the same literal `SeparatedBy G` certificate.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem HalfOpenLatticeBox.SeparatedBy.weaken_gap {d : ℕ} {B C : HalfOpenLatticeBox d}
    {large small : ℤ} (h : B.SeparatedBy C large) (hg : small ≤ large) : B.SeparatedBy C small := by
  obtain ⟨i, h | h⟩ := h
  · exact ⟨i, Or.inl (by omega)⟩
  · exact ⟨i, Or.inr (by omega)⟩







end ContinuousRectangleTilings

end

/-! The union of actual common-phase pieces has zero projected charge,
even when some ribs, rooms and enclosures overlap. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.phaseAlignedBoxUnion_charge_zero_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    {ι : Type} (I : Finset ι) (W : ι → HalfOpenLatticeBox 3) (axis : Fin 3) (phase : ℤ)
    (hPhase : ∀ r ∈ I, (W r).lower axis ≡ phase [ZMOD (M : ℤ)] ∧
      (W r).upper axis ≡ phase [ZMOD (M : ℤ)]) :
    finiteRegionCharge P (I.biUnion fun r => (W r).finsetCells) = 0 := by
  classical
  let B (r : ↥I) := W r.val
  let J := (Finset.univ : Finset ↥I)
  let eqv := Fintype.equivFin ↥I
  let order (r : ↥I) : ℕ := (eqv r).val
  let G := ownedGridBoxes J B order
  have hRank : Function.Injective order := fun _ _ he => eqv.injective (Fin.ext he)
  have hRank' : ∀ r ∈ J, ∀ s ∈ J, ((B r).cells ∩ (B s).cells).Nonempty →
      order r = order s → r = s := fun _ _ _ _ _ he => hRank he
  have hGrid : (G.biUnion fun c => c.2.finsetCells) = I.biUnion (fun r => (W r).finsetCells) := by
    ext x
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨r, C⟩, hC, hx⟩
      have hOwn := owner_of_mem_ownedGridBox hC ((C.mem_finsetCells_iff x).mp hx)
      exact ⟨r.val, r.property, ((W r.val).mem_finsetCells_iff x).mpr hOwn.2.1⟩
    · rintro ⟨r, hr, hx⟩
      obtain ⟨c, hc, _⟩ := existsUnique_ownedGridBox hRank'
        ⟨⟨r, hr⟩, Finset.mem_univ _, ((W r).mem_finsetCells_iff x).mp hx⟩
      exact ⟨c, hc.1, (c.2.mem_finsetCells_iff x).mpr hc.2⟩
  have hApart : (G : Set (↥I × HalfOpenLatticeBox 3)).PairwiseDisjoint (fun c => c.2.finsetCells) := by
    intro c hc d hd hcd
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hcx := (c.2.mem_finsetCells_iff x).mp hx
    have hdx := (d.2.mem_finsetCells_iff x).mp hy
    have hOwn := owner_of_mem_ownedGridBox hc hcx
    obtain ⟨e, _, hUnique⟩ := existsUnique_ownedGridBox hRank' ⟨c.1, hOwn.1, hOwn.2.1⟩
    exact hcd ((hUnique c ⟨hc, hcx⟩).trans (hUnique d ⟨hd, hdx⟩).symm)
  rw [← hGrid]
  unfold finiteRegionCharge
  rw [Finset.sum_biUnion hApart]
  apply Finset.sum_eq_zero
  intro c hc
  obtain ⟨hOwner, hCell, _⟩ := mem_ownedGridBoxes.mp hc
  have phase_of_cut (q : ℤ) (hq : q ∈ interactingBoxLevels J B c.1 axis) :
      q ≡ phase [ZMOD (M : ℤ)] := by
    obtain ⟨r, _, _, he | he⟩ := interactingBoxLevel_source hOwner hq
    · exact he.symm ▸ (hPhase r.val r.property).1
    · exact he.symm ▸ (hPhase r.val r.property).2
  have hl := phase_of_cut (c.2.lower axis) (hCell axis).1
  have hu := phase_of_cut (c.2.upper axis) (hCell axis).2.1
  have hd : (M : ℤ) ∣ c.2.upper axis - c.2.lower axis := Int.modEq_iff_dvd.mp (hl.trans hu.symm)
  exact hP.finiteRegionCharge_periodicSide_three M hM c.2
    (fun j => ((hCell j).2.2.1).le) axis hd

end ContinuousRectangleTilings

end

/-! Assemble the exact unary slot certificate from actual normal-first
producer boxes and their derived planar exterior. Charge and movie-product
paths are proved here, rather than supplied as slot premises. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes
open scoped Classical

private theorem box_reindex_inverse (B : HalfOpenLatticeBox 3) (e : Fin 3 ≃ Fin 3) :
    (B.reindex e).reindex e.symm = B := by
  apply HalfOpenLatticeBox.ext <;> funext j <;>
    simp [HalfOpenLatticeBox.reindex, reindexSite_apply]

namespace FixedRunParking.UnaryParkingConnectors

variable {ι κ ν : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish arrival : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}

theorem NativeSlotGeometry.of_nativeFirst_planar_family
    (hP : TwoAxisCondition P) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (D : UnaryParkingConnectors (P := P) R C hCount arrival minWidth) (p : ↥I)
    {pad : ℕ} (window : SelectedLiteralPhaseWindow ambient (source p.val).phaseGroup pad)
    (gridMesh growth : ℕ) (basePhase : Site 3) (physical : Finset (Site 3))
    (N : Finset ν) (F : ν → HalfOpenLatticeBox 3) :
    let axis := (source p.val).normal
    let eMovie := phaseMovieFirstEquiv movie axis
    let f := phaseLateralEquiv movie axis eMovie (phaseMovieFirstEquiv_spec movie axis)
    let e := phaseNativeFirstEquiv axis f
    let A := ambient.reindex e
    let W := fun q => (F q).reindex e.symm
    (∀ q ∈ N, (F q).IsNestedIn (A.axisSlab 0 window.start window.finish) ∧
      (F q).lower 0 ≡ window.start [ZMOD (M : ℤ)] ∧ (F q).upper 0 ≡ window.start [ZMOD (M : ℤ)]) →
    physical ⊆ phaseCapCells ambient axis window.start window.finish ∪ N.biUnion (fun q => (W q).finsetCells) →
    physical ⊆ ambient.finsetCells →
    finiteRegionCharge (deleteAxisPalette P movie) (ambient.finsetCells \ physical) = 0 →
    (∀ q ∈ N, ∀ j ≠ (0 : Fin 3),
      (F q).lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase (e j)) gridMesh ∧
      (F q).upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase (e j)) gridMesh) →
    (∀ b : Bool, ∀ q ∈ N,
      ((if b then (R.parked p.val).footprint else (source p.val).footprint).reindex e).SeparatedBy (F q) 1) →
    (∀ q ∈ I.erase p.val, ∀ v ∈ N,
      ((R.state (unaryOrder I) (unaryOrder I p.val) q).footprint.reindex e).SeparatedBy (F v) ((1 + growth : ℕ) : ℤ)) →
    0 < (C.cell (unaryOrder I p.val)).width →
    (∀ k < window.n, let z := window.start + ((k * (M : ℕ) : ℕ) : ℤ)
      RegionPathConnected LatticeUnitAdjacent
        ((tailLatticeBox A).cells \ {u | liftSite z u ∈ N.biUnion (fun q => (F q).finsetCells)})) →
    (∀ k < window.n, let z := window.start + ((k * (M : ℕ) : ℕ) : ℤ)
      ((tailLatticeBox A).cells \ {u | liftSite z u ∈ N.biUnion (fun q => (F q).finsetCells)}).Nonempty) →
    NativeSlotGeometry D p window gridMesh growth basePhase physical N W := by
  intro axis eMovie f e A W hNative hPhysical hInside hRaw hGrid hSources hContinuing hHeight hConn hNE
  have hAxis : e 0 = axis := phaseNativeFirstEquiv_zero axis f
  have hInvAxis : e.symm axis = 0 := by rw [← hAxis, Equiv.symm_apply_apply]
  have hPhase (q : ν) (hq : q ∈ N) :
      (W q).lower axis ≡ window.start [ZMOD (M : ℤ)] ∧
      (W q).upper axis ≡ window.start [ZMOD (M : ℤ)] := by
    simpa only [W, HalfOpenLatticeBox.reindex, reindexSite_apply, hInvAxis] using (hNative q hq).2
  have hNativeNest (q : ν) (hq : q ∈ N) :
      (W q).IsNestedIn (ambient.axisSlab axis window.start window.finish) := by
    have hn := (hNative q hq).1.reindex e.symm
    have heq : (A.axisSlab 0 window.start window.finish).reindex e.symm =
        ambient.axisSlab axis window.start window.finish := by
      rw [HalfOpenLatticeBox.reindex_axisSlab]
      change ((ambient.reindex e).reindex e.symm).axisSlab (e 0) _ _ = _
      rw [box_reindex_inverse, hAxis]
    rw [heq] at hn
    exact hn
  have hQPeriod (T : Box 3) (hT : T ∈ deleteAxisPalette P movie) (j : Fin 3) : (T j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
    exact hM S hS (movie.succAbove j)
  have paths (k : ℕ) (hk : k < window.n) := by
    let z := window.start + ((k * (M : ℕ) : ℕ) : ℤ)
    have hZ : z ≡ window.start [ZMOD (M : ℤ)] := by
      have hd : (M : ℕ) ∣ k * (M : ℕ) := dvd_mul_left _ _
      simpa only [z, add_zero] using (Int.ModEq.refl window.start).add
        (Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hd))
    exact nativeFirst_phaseSlice_to_moviePrisms ambient axis f N F M z
      (C.cell (unaryOrder I p.val)).lower (C.cell (unaryOrder I p.val)).width hHeight
      (fun q hq => (hNative q hq).2.2.trans hZ.symm) (hConn k hk) (hNE k hk)
  refine ⟨fun q hq => ⟨hNativeNest q hq, hPhase q hq⟩,
    (hP.deleteAxisPalette movie).phaseAlignedBoxUnion_charge_zero_three M hQPeriod N W axis window.start hPhase,
    hPhysical, hInside, hRaw, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq j hj
    have hk : e.symm j ≠ 0 := by intro he; apply hj; rw [← e.apply_symm_apply j, he, hAxis]
    simpa only [W, A, HalfOpenLatticeBox.reindex, reindexSite_apply, Equiv.apply_symm_apply] using
      hGrid q hq (e.symm j) hk
  · intro b q hq
    simpa only [box_reindex_inverse] using (hSources b q hq).reindex e.symm
  · dsimp only
    intro k hk
    exact (paths k hk).1
  · dsimp only
    intro k hk
    exact (paths k hk).2
  · intro q hq v hv
    simpa only [box_reindex_inverse] using (hContinuing q hq v hv).reindex e.symm

end FixedRunParking.UnaryParkingConnectors
end ContinuousRectangleTilings

end

/-! Move the completed full physical wrapper back to the original axes. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem originalPhaseWrapper_of_reindexed {P : Finset (Box 3)} {κ : Type}
    (A : HalfOpenLatticeBox 3) (axis : Fin 3) (e : Fin 3 ≃ Fin 3) (hE : e 0 = axis)
    (lo hi : ℤ) (I : Finset κ) (F : κ → HalfOpenLatticeBox 3)
    (physical foreign : Finset (Site 3)) :
    let W := fun i => (F i).reindex e.symm
    let orig := phaseCapCells A axis lo hi ∪ I.biUnion (fun i => (W i).finsetCells)
    let norm := phaseCapCells (A.reindex e) 0 lo hi ∪ I.biUnion (fun i => (F i).finsetCells)
    (reindexRegion e physical ⊆ norm ↔ physical ⊆ orig) ∧
    (FiniteRegionTiling (reindexPalette e P) ((norm \ reindexRegion e physical) \ reindexRegion e foreign) ↔
      FiniteRegionTiling P ((orig \ physical) \ foreign)) := by
  intro W orig norm
  have hAxis : e.symm axis = 0 := by rw [← hE, Equiv.symm_apply_apply]
  have hW (i : κ) : reindexRegion e (W i).finsetCells = (F i).finsetCells := by
    rw [show (W i).finsetCells = reindexRegion e.symm (F i).finsetCells from
      HalfOpenLatticeBox.reindex_finsetCells (F i) e.symm]
    exact reindexRegion_symm_reindex e.symm (F i).finsetCells
  have hNorm : reindexRegion e orig = norm := by
    change reindexRegion e (phaseCapCells A axis lo hi ∪ I.biUnion (fun i => (W i).finsetCells)) = norm
    rw [reindexRegion_union, phaseCaps_reindex, hAxis, reindexRegion_biUnion]
    simp only [hW, norm]
  have hFull : reindexRegion e ((orig \ physical) \ foreign) =
      (norm \ reindexRegion e physical) \ reindexRegion e foreign := by
    rw [reindexRegion_sdiff e (orig \ physical) foreign, reindexRegion_sdiff e orig physical, hNorm]
  constructor
  · rw [← hNorm]
    change Finset.map _ physical ⊆ Finset.map _ orig ↔ physical ⊆ orig
    exact Finset.map_subset_map
  · constructor
    · intro h
      rw [← hFull] at h
      simpa only [reindexPalette_symm_reindex, reindexRegion_symm_reindex] using h.reindex e.symm
    · intro h
      exact hFull ▸ h.reindex e

end ContinuousRectangleTilings

end

/-! The three normal-first projected palettes of one four-dimensional
movie share every original side period and the two-axis condition. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings







theorem TwoAxisCondition.phaseNativePalette {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (movie : Fin 4) (axis : Fin 3) : TwoAxisCondition (phaseNativePalette P movie axis) :=
  (hP.deleteAxisPalette movie).reindexPalette (phaseNativeCoordinates movie axis)

theorem phaseNativePalette_period {P : Finset (Box 4)} (movie : Fin 4) (axis : Fin 3) (M : ℕ)
    (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ M) :
    ∀ T ∈ phaseNativePalette P movie axis, ∀ j, (T j : ℕ) ∣ M := by
  intro T hT j
  obtain ⟨S, hS, rfl⟩ := Finset.mem_map.mp hT
  obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hS
  exact hM U hU (movie.succAbove (phaseNativeCoordinates movie axis j))

theorem exists_commonPositiveFinThreeThreshold (n : Fin 3 → ℕ) (h : ∀ i, 0 < n i) :
    ∃ N : ℕ, 0 < N ∧ ∀ i, n i ≤ N := by
  have hBound (i : Fin 3) : n i ≤ Finset.univ.sup n := Finset.le_sup (Finset.mem_univ i)
  exact ⟨Finset.univ.sup n, (h 0).trans_le (hBound 0), hBound⟩

end ContinuousRectangleTilings

end

/-! Uniform finite-family thresholds can be increased before choosing
geometry. Actual inputs with larger bounds imply each axis's inputs. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedPhaseInputs

variable {κ ι : Type} {A : HalfOpenLatticeBox 3} {raw : κ → HalfOpenLatticeBox 3}
  {J I : Finset ι} {foreign : ι → HalfOpenLatticeBox 3} {normal helper : ι → Fin 3}
  {lo hi : ℤ} {grid : Site 3} {M fine physicalBound rodBound earlyGap : ℕ}
  {minimum minimum' : ℕ} {guard guard' width width' height height' : ℤ}

theorem mono_thresholds
    (X : ProjectedPhaseInputs A raw J I foreign normal helper lo hi grid M fine minimum' physicalBound rodBound earlyGap
      guard' width' height')
    (hMinimum : minimum ≤ minimum') (hGuard : guard ≤ guard') (hWidth : width ≤ width') (hHeight : height ≤ height') :
    ProjectedPhaseInputs A raw J I foreign normal helper lo hi grid M fine minimum physicalBound rodBound earlyGap
      guard width height := by
  refine ⟨X.ambientOrder, X.lower, X.upper, X.phase, hHeight.trans X.normalRoom,
    fun j => hWidth.trans (X.transverseRoom j), X.rawNest, ?_, ?_, ?_, ?_,
    X.foreignNest, X.foreignWidth, X.foreignWalls, X.continuingSub, X.continuingPeriod,
    X.continuingPair, X.continuingCuts, X.continuingCap⟩
  · intro i j
    exact ⟨(Int.ofNat_le.mpr hMinimum).trans (X.rawSize i j).1, (X.rawSize i j).2⟩
  · intro i j
    exact ⟨(X.rawWalls i j).1.imp_right (hGuard.trans ·), (X.rawWalls i j).2.imp_right (hGuard.trans ·)⟩
  · intro i j hij
    exact (X.rawPair hij).weaken_gap hGuard
  · intro i r hr
    exact (X.rawForeign i r hr).weaken_gap hGuard

end ContinuousRectangleTilings.ProjectedPhaseInputs

end

/-! Select common early and late thresholds for all three native-first
projected palettes of a four-dimensional movie. Every returned solver is
the actual positive projected construction. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings



theorem TwoAxisCondition.exists_uniformPhaseSpines_four {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ capMinimum fineMinimum : ℕ, 0 < capMinimum ∧ 0 < fineMinimum ∧
    ∀ (fine : ℕ+) (physicalBound rodBound capDepth nativeCount foreignCount earlyGap : ℕ),
      fineMinimum ≤ (fine : ℕ) → (M : ℕ) ∣ (fine : ℕ) →
    ∃ guard width height : ℤ, 0 < guard ∧ 0 < width ∧ 0 < height ∧
      ∀ axis : Fin 3, ProjectedPhaseSpineAt (ContinuousRectangleTilings.phaseNativePalette P movie axis) M fine minimum capMinimum
        physicalBound rodBound capDepth nativeCount foreignCount earlyGap guard width height := by
  have each (axis : Fin 3) := (hP.phaseNativePalette movie axis).exists_uniformProjectedPhaseSpine_three
  choose d hd start using each
  obtain ⟨D, hD, hDbound⟩ := exists_commonPositiveFinThreeThreshold d hd
  refine ⟨D, hD, ?_⟩
  intro M hM hDM
  have atM (axis : Fin 3) := start axis M (phaseNativePalette_period movie axis M hM) ((hDbound axis).trans hDM)
  choose minAxis hMinAxis atA using atM
  obtain ⟨minimum, hMinimum, hMinBound⟩ := exists_commonPositiveFinThreeThreshold minAxis hMinAxis
  refine ⟨minimum, hMinimum, ?_⟩
  intro a ha haM
  have atBaseline (axis : Fin 3) := atA axis a ((hMinBound axis).trans ha) haM
  choose capAxis fineAxis hCapAxis hFineAxis atFine using atBaseline
  obtain ⟨capMinimum, hCapMinimum, hCapBound⟩ := exists_commonPositiveFinThreeThreshold capAxis hCapAxis
  obtain ⟨fineMinimum, hFineMinimum, hFineBound⟩ := exists_commonPositiveFinThreeThreshold fineAxis hFineAxis
  refine ⟨capMinimum, fineMinimum, hCapMinimum, hFineMinimum, ?_⟩
  intro fine physicalBound rodBound capDepth nativeCount foreignCount earlyGap hFine hFinePeriod
  have atSize (axis : Fin 3) := atFine axis fine physicalBound rodBound capDepth nativeCount foreignCount earlyGap
    ((hFineBound axis).trans hFine) hFinePeriod
  choose g w h hg hw hh solve using atSize
  have hgNat (axis : Fin 3) : 0 < (g axis).toNat := by have hp := hg axis; omega
  have hwNat (axis : Fin 3) : 0 < (w axis).toNat := by have hp := hw axis; omega
  have hhNat (axis : Fin 3) : 0 < (h axis).toNat := by have hp := hh axis; omega
  obtain ⟨commonG, hCommonG, hGnat⟩ := exists_commonPositiveFinThreeThreshold (fun axis => (g axis).toNat) hgNat
  obtain ⟨commonW, hCommonW, hWnat⟩ := exists_commonPositiveFinThreeThreshold (fun axis => (w axis).toNat) hwNat
  obtain ⟨commonH, hCommonH, hHnat⟩ := exists_commonPositiveFinThreeThreshold (fun axis => (h axis).toNat) hhNat
  have hG (axis : Fin 3) : g axis ≤ (commonG : ℤ) := by have hp := hGnat axis; omega
  have hW (axis : Fin 3) : w axis ≤ (commonW : ℤ) := by have hp := hWnat axis; omega
  have hH (axis : Fin 3) : h axis ≤ (commonH : ℤ) := by have hp := hHnat axis; omega
  refine ⟨(commonG : ℤ), (commonW : ℤ), (commonH : ℤ), Int.natCast_pos.mpr hCommonG,
    Int.natCast_pos.mpr hCommonW, Int.natCast_pos.mpr hCommonH, ?_⟩
  intro axis κ ι _ A raw J I foreign normal helper lo hi grid hCount hForeignCount hCap hCapLo hCapHi inputs hZero
  have hCap' (b : Bool) : phaseCapSideDepth A lo hi b = 0 ∨ capAxis axis ≤ phaseCapSideDepth A lo hi b :=
    (hCap b).imp_right (fun hc => (hCapBound axis).trans hc)
  exact solve axis A raw J I foreign normal helper lo hi grid hCount hForeignCount hCap' hCapLo hCapHi
    (inputs.mono_thresholds (hMinBound axis) (hG axis) (hW axis) (hH axis)) hZero

end ContinuousRectangleTilings

end

/-! The grouped held rooms are used for geometric selection. Their
already positive interiors restore the original literal physical holes. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem grouped_physical_complement_charge_zero {d : ℕ} {P : Finset (Box d)}
    {ambient physical grouped : Finset (Site d)}
    (hSub : physical ⊆ grouped) (hAmbient : grouped ⊆ ambient)
    (hZero : finiteRegionCharge P (ambient \ physical) = 0)
    (hPatch : FiniteRegionTiling P (grouped \ physical)) :
    finiteRegionCharge P (ambient \ grouped) = 0 := by
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ hAmbient, sub_eq_zero]
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ (hSub.trans hAmbient), sub_eq_zero] at hZero
  have hp := hPatch.charge_eq_zero
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ hSub, sub_eq_zero] at hp
  exact hZero.trans hp.symm



end ContinuousRectangleTilings

end

/-! Keep the actual phase cuts and their two literal cap depths in
the normal-first chart. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

theorem SelectedLiteralPhaseWindow.reindexedCapReadback {M : ℕ+} {A : HalfOpenLatticeBox 3}
    {r : CollectorPhaseGroup M} {pad : ℕ} (W : SelectedLiteralPhaseWindow A r pad)
    (e : Fin 3 ≃ Fin 3) (he : e 0 = r.1) :
    let B := A.reindex e
    B.lower 0 ≤ W.start ∧ W.finish ≤ B.upper 0 ∧ W.finish ≡ W.start [ZMOD (M : ℤ)] ∧
    W.start - B.lower 0 ≤ ((pad + (M : ℕ) : ℕ) : ℤ) ∧ B.upper 0 - W.finish ≤ ((pad + (M : ℕ) : ℕ) : ℤ) ∧
    ∀ b : Bool, phaseCapSideDepth B W.start W.finish b = 0 ∨ pad ≤ phaseCapSideDepth B W.start W.finish b := by
  intro B
  have hl : B.lower 0 = A.lower r.1 := congrArg A.lower he
  have hu : B.upper 0 = A.upper r.1 := congrArg A.upper he
  refine ⟨hl.symm ▸ W.startInside, hu.symm ▸ W.finishInside,
    W.finishPhase.trans W.startPhase.symm, ?_, ?_, ?_⟩
  · rw [hl]
    exact W.lowerDepth.le
  · rw [hu]
    exact W.upperDepth.le
  · intro b
    cases b
    · simp only [phaseCapSideDepth, Bool.false_eq_true, if_false, hl]
      have h := W.lowerAtWall
      split at h
      · exact Or.inl (by rw [h, sub_self]; rfl)
      · have hc := Int.toNat_of_nonneg (sub_nonneg.mpr W.startInside)
        exact Or.inr (Int.ofNat_le.mp (hc.symm ▸ h))
    · simp only [phaseCapSideDepth, if_true, hu]
      have h := W.upperAtWall
      change (if A.upper r.1 ≡ (r.2.val : ℤ) [ZMOD (M : ℤ)] then W.finish = A.upper r.1
        else (pad : ℤ) ≤ A.upper r.1 - W.finish) at h
      split at h
      · exact Or.inl (by rw [h, sub_self]; rfl)
      · have hc := Int.toNat_of_nonneg (sub_nonneg.mpr W.finishInside)
        exact Or.inr (Int.ofNat_le.mp (hc.symm ▸ h))

end ContinuousRectangleTilings

end

/-! Register the original reserved continuing boxes and the two literal
faces of a unary move in its normal-first projected chart. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical





theorem unaryPhaseForeign_reserved {ι : Type} (e : Fin 3 ≃ Fin 3)
    (I : Finset ι) (E : ι → HalfOpenLatticeBox 3) (ends : Bool → HalfOpenLatticeBox 3) :
    (I.disjSum (∅ : Finset Bool)).biUnion (fun q => (unaryPhaseForeign e E ends q).finsetCells) =
      reindexRegion e (I.biUnion (fun q => (E q).finsetCells)) := by
  rw [reindexRegion_biUnion]
  ext u
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨q | b, hq, hu⟩
    · exact ⟨q, Finset.inl_mem_disjSum.mp hq, by simpa [unaryPhaseForeign, HalfOpenLatticeBox.reindex_finsetCells] using hu⟩
    · exact (Finset.notMem_empty b (Finset.inr_mem_disjSum.mp hq)).elim
  · rintro ⟨q, hq, hu⟩
    exact ⟨.inl q, Finset.inl_mem_disjSum.mpr hq, by
      simpa [unaryPhaseForeign, HalfOpenLatticeBox.reindex_finsetCells] using hu⟩

theorem unaryPhaseRaw_reindex {κ : Type} [Fintype κ] (e : Fin 3 ≃ Fin 3)
    (raw : κ → HalfOpenLatticeBox 3) :
    (Finset.univ.biUnion (fun i => ((raw i).reindex e).finsetCells)) =
      reindexRegion e (Finset.univ.biUnion (fun i => (raw i).finsetCells)) := by
  rw [reindexRegion_biUnion]
  exact Finset.biUnion_congr rfl (fun i _ => HalfOpenLatticeBox.reindex_finsetCells (raw i) e)



end ContinuousRectangleTilings

end

/-! Coordinate the common period, residue-one baseline, phase pad and
fixed source grid floors before count-dependent phase geometry. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section

namespace ContinuousRectangleTilings

theorem bound_le_twoWindowGridPhaseWidth (period bound depth : ℕ) :
    bound ≤ twoWindowGridPhaseWidth period bound depth := by
  dsimp only [twoWindowGridPhaseWidth, endpointAvoidanceWidth]
  omega

theorem fineMinimum_le_sharedGrid (fineMinimum bound period gridMesh : ℕ) (depth : Fin 3 → ℕ)
    (hFine : fineMinimum ≤ bound)
    (hGrid : ∀ axis, twoWindowGridPhaseWidth period bound (depth axis) ≤ gridMesh) :
    fineMinimum ≤ gridMesh :=
  hFine.trans ((bound_le_twoWindowGridPhaseWidth period bound (depth 0)).trans (hGrid 0))









end ContinuousRectangleTilings

end

/-! Apply the normal-first spine certificate to the literal unary slot. -/

set_option autoImplicit false
set_option maxHeartbeats 6900000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

namespace FixedRunParking.UnaryParkingConnectors

variable {ι κ ν σ : Type} [Fintype ν] {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish arrival : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}

theorem tile_of_positivePhaseSpine_withStationary
    (hP : TwoAxisCondition P) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (D : UnaryParkingConnectors (P := P) R C hCount arrival minWidth) (p : ↥I)
    {pad : ℕ} (window : SelectedLiteralPhaseWindow ambient (source p.val).phaseGroup pad)
    (gridMesh growth : ℕ) (basePhase : Site 3) (physical : Finset (Site 3))
    (fixed : Finset σ) (fixedClip : σ → PeriodicMovieClip M movie)
    (E : ι ⊕ σ → HalfOpenLatticeBox 3) (F : ν → HalfOpenLatticeBox 3) :
    let slot := C.cell (unaryOrder I p.val)
    let axis := (source p.val).normal
    let eMovie := phaseMovieFirstEquiv movie axis
    let f := phaseLateralEquiv movie axis eMovie (phaseMovieFirstEquiv_spec movie axis)
    let e := phaseNativeFirstEquiv axis f
    let A := ambient.reindex e
    let moving := I.erase p.val
    let live := moving.disjSum fixed
    let activeClip := Sum.elim (R.state (unaryOrder I) (unaryOrder I p.val)) fixedClip
    let rawRod := fun q => (activeClip q).footprint
    let raw := live.biUnion (fun q => (rawRod q).finsetCells)
    let outside := live.biUnion (fun q => (E q).finsetCells)
    let Q := deleteAxisPalette P movie
    PositivePhaseSpine (reindexPalette e Q) A window.start window.finish M gridMesh
      (fun j => basePhase (e j)) (reindexRegion e physical) (reindexRegion e outside) F →
    finiteRegionCharge Q (ambient.finsetCells \ physical) = 0 →
    0 < slot.width →
    (∀ b : Bool, ∀ v, ((if b then (R.parked p.val).footprint else (source p.val).footprint).reindex e).SeparatedBy (F v) 1) →
    (∀ q ∈ live, ∀ v, ((rawRod q).reindex e).SeparatedBy (F v) ((1 + growth : ℕ) : ℤ)) →
    (∀ {μ : Type} (N : Finset μ) (W : μ → HalfOpenLatticeBox 3),
      NativeSlotGeometry D p window gridMesh growth basePhase physical N W →
      (∀ q ∈ fixed, ∀ v ∈ N, (fixedClip q).footprint.SeparatedBy (W v) ((1 + growth : ℕ) : ℤ)) →
      FiniteRegionTiling Q (((phaseCapCells ambient axis window.start window.finish ∪
        N.biUnion (fun i => (W i).finsetCells)) \ physical) \ outside) →
      FiniteRegionTiling P (extrudedRegion movie slot.lower slot.width (ambient.finsetCells \ (physical ∪ raw)) \
        ((D.X p).incoming.movieCells ∪ (D.Y p).outgoing.movieCells))) →
    FiniteRegionTiling P (extrudedRegion movie slot.lower slot.width (ambient.finsetCells \ (physical ∪ raw)) \
      ((D.X p).incoming.movieCells ∪ (D.Y p).outgoing.movieCells)) := by
  intro slot axis eMovie f e A moving live activeClip rawRod raw outside Q H hZero hHeight hSource hContinue close
  let W := fun q => (F q).reindex e.symm
  have hE : e 0 = axis := phaseNativeFirstEquiv_zero axis f
  obtain ⟨hRaw, hTile⟩ := originalPhaseWrapper_of_reindexed (P := Q) ambient axis e hE
    window.start window.finish Finset.univ F physical outside
  have hPhys := hRaw.mp H.physicalInWrapper
  have hPos := hTile.mp H.positive
  have hAmbient : physical ⊆ ambient.finsetCells := by
    have he : A.finsetCells = reindexRegion e ambient.finsetCells :=
      HalfOpenLatticeBox.reindex_finsetCells ambient e
    have h := H.physicalInAmbient
    rw [he] at h
    exact Finset.map_subset_map.mp h
  have hCuts (k : ℕ) (hk : k < window.n) :
      window.start ≤ window.start + ((k * (M : ℕ) : ℕ) : ℤ) ∧
        window.start + ((k * (M : ℕ) : ℕ) : ℤ) < window.finish := by
    refine ⟨by omega, ?_⟩
    unfold SelectedLiteralPhaseWindow.finish
    have hm := Nat.mul_lt_mul_of_pos_right hk M.pos
    exact Int.add_lt_add_left (Int.ofNat_lt.mpr hm) _
  have hSlot : NativeSlotGeometry D p window gridMesh growth basePhase physical Finset.univ W :=
    NativeSlotGeometry.of_nativeFirst_planar_family hP hM D p window gridMesh growth basePhase physical Finset.univ F
      (fun i _ => H.normal i) hPhys hAmbient hZero (fun i _ => H.fineCuts i)
      (fun b i _ => hSource b i)
      (fun q hq i _ => hContinue (.inl q) (Finset.inl_mem_disjSum.mpr hq) i) hHeight
      (fun k hk => (H.slice _ (hCuts k hk).1 (hCuts k hk).2).1)
      (fun k hk => (H.slice _ (hCuts k hk).1 (hCuts k hk).2).2)
  have hFixed (q : σ) (hq : q ∈ fixed) (v : ν) (_ : v ∈ (Finset.univ : Finset ν)) :
      (fixedClip q).footprint.SeparatedBy (W v) ((1 + growth : ℕ) : ℤ) := by
    have h := hContinue (.inr q) (Finset.inr_mem_disjSum.mpr hq) v
    obtain ⟨j, hj⟩ := h
    refine ⟨e j, ?_⟩
    simpa only [W, HalfOpenLatticeBox.reindex, reindexSite_apply, Equiv.symm_apply_apply] using hj
  exact close Finset.univ W hSlot hFixed hPos

end FixedRunParking.UnaryParkingConnectors

namespace FixedRunParking.UnaryParkingConnectors

open scoped Classical

variable {ι κ υ σ : Type} [Fintype υ] {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish arrival : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}

theorem tile_reserved_grouped_phase_withStationary
    (hP : TwoAxisCondition P) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (D : UnaryParkingConnectors (P := P) R C hCount arrival minWidth) (p : ↥I)
    {pad : ℕ} (window : SelectedLiteralPhaseWindow ambient (source p.val).phaseGroup pad)
    (gridMesh growth minimum capMinimum oldBound rodBound nativeCount foreignCount : ℕ)
    (guard width height : ℤ)
    (basePhase : Site 3) (physical : Finset (Site 3))
    (fixed : Finset σ) (fixedClip : σ → PeriodicMovieClip M movie)
    (boxes : υ → HalfOpenLatticeBox 3) (E : ι ⊕ σ → HalfOpenLatticeBox 3) (helper : ι ⊕ σ → Fin 3) :
    let slot := C.cell (unaryOrder I p.val)
    let axis := (source p.val).normal
    let e := phaseNativeCoordinates movie axis
    let A := ambient.reindex e
    let moving := I.erase p.val
    let live := moving.disjSum fixed
    let activeClip := Sum.elim (R.state (unaryOrder I) (unaryOrder I p.val)) fixedClip
    let rawRod := fun q => (activeClip q).footprint
    let raw := live.biUnion (fun q => (rawRod q).finsetCells)
    let outside := live.biUnion (fun q => (E q).finsetCells)
    let grouped := Finset.univ.biUnion (fun i => (boxes i).finsetCells)
    let ends := fun b : Bool => if b then (R.parked p.val).footprint else (source p.val).footprint
    let foreign := unaryPhaseForeign e E ends
    let foreignIndex := live.disjSum (Finset.univ : Finset Bool)
    let continuing := live.disjSum (∅ : Finset Bool)
    let normal := unaryPhaseForeignNormal e axis (fun q => (activeClip q).normal)
    let helperAt := Sum.elim (fun q => e.symm (helper q)) (fun _ => 0)
    let grid := fun j => basePhase (e j)
    let Q := deleteAxisPalette P movie
    ProjectedPhaseSpineAt (phaseNativePalette P movie axis) M gridMesh minimum capMinimum oldBound rodBound
      (pad + (M : ℕ)) nativeCount foreignCount (1 + growth) guard width height →
    ProjectedPhaseInputs A (fun i => (boxes i).reindex e) foreignIndex continuing foreign normal helperAt
      window.start window.finish grid M gridMesh minimum oldBound rodBound (1 + growth) guard width height →
    Fintype.card υ ≤ nativeCount → live.card + 2 ≤ foreignCount → capMinimum ≤ pad →
    physical ⊆ grouped → grouped ⊆ ambient.finsetCells →
    Disjoint outside grouped → FiniteRegionTiling Q (grouped \ physical) →
    finiteRegionCharge Q (ambient.finsetCells \ physical) = 0 →
    0 < slot.width → (∀ q ∈ live, (rawRod q).IsNestedIn (E q)) →
    (∀ {μ : Type} (N : Finset μ) (W : μ → HalfOpenLatticeBox 3),
      NativeSlotGeometry D p window gridMesh growth basePhase physical N W →
      (∀ q ∈ fixed, ∀ v ∈ N, (fixedClip q).footprint.SeparatedBy (W v) ((1 + growth : ℕ) : ℤ)) →
      FiniteRegionTiling Q (((phaseCapCells ambient axis window.start window.finish ∪
        N.biUnion (fun i => (W i).finsetCells)) \ physical) \ outside) →
      FiniteRegionTiling P (extrudedRegion movie slot.lower slot.width (ambient.finsetCells \ (physical ∪ raw)) \
        ((D.X p).incoming.movieCells ∪ (D.Y p).outgoing.movieCells))) →
    FiniteRegionTiling P (extrudedRegion movie slot.lower slot.width (ambient.finsetCells \ (physical ∪ raw)) \
      ((D.X p).incoming.movieCells ∪ (D.Y p).outgoing.movieCells)) := by
  intro slot axis e A moving live activeClip rawRod raw outside grouped ends foreign foreignIndex continuing normal helperAt grid Q
    solve input hCountRaw hCountRod hPad hSub hIn hAway hPatch hZero hHeight hNest close
  have hE : e 0 = (source p.val).phaseGroup.1 := phaseNativeCoordinates_zero movie axis
  obtain ⟨_, _, _, hCapLo, hCapHi, hCap⟩ := window.reindexedCapReadback e hE
  have hCap' (b : Bool) : phaseCapSideDepth A window.start window.finish b = 0 ∨
      capMinimum ≤ phaseCapSideDepth A window.start window.finish b := (hCap b).imp_right (hPad.trans ·)
  have hRodCount : foreignIndex.card ≤ foreignCount := by
    change (live.disjSum (Finset.univ : Finset Bool)).card ≤ foreignCount
    rwa [Finset.card_disjSum, Finset.card_univ, Fintype.card_bool]
  have hGroupedZero := grouped_physical_complement_charge_zero hSub hIn hZero hPatch
  have hNorm := (finiteRegionCharge_reindex_zero_iff e Q (ambient.finsetCells \ grouped)).mpr hGroupedZero
  rw [reindexRegion_sdiff, ← HalfOpenLatticeBox.reindex_finsetCells, ← unaryPhaseRaw_reindex e boxes] at hNorm
  obtain ⟨H⟩ := solve A (fun i => (boxes i).reindex e) foreignIndex continuing foreign normal helperAt
    window.start window.finish grid hCountRaw hRodCount hCap' hCapLo hCapHi input hNorm
  have hg := unaryPhaseRaw_reindex e boxes
  have hf := unaryPhaseForeign_reserved e live E ends
  rw [hg, hf] at H
  have hpSub : reindexRegion e physical ⊆ reindexRegion e grouped := Finset.map_subset_map.mpr hSub
  have hpAway : Disjoint (reindexRegion e outside) (reindexRegion e grouped) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp hAway ((mem_reindexRegion _ _ _).mp hu) ((mem_reindexRegion _ _ _).mp hv)
  have hpPatch := hPatch.reindex e
  rw [reindexRegion_sdiff] at hpPatch
  have H' := H.restore_physical hpSub hpAway hpPatch
  letI : Fintype H'.key := H'.finite
  apply tile_of_positivePhaseSpine_withStationary hP hM D p window gridMesh growth basePhase physical fixed fixedClip
    E H'.W H'.positive hZero hHeight _ _ close
  · intro b i
    have h := (H'.clearance (Sum.inr b) (Finset.inr_mem_disjSum.mpr (Finset.mem_univ b)) i).symm
    exact h.weaken_gap (by have hn := Int.natCast_nonneg growth; push_cast at *; omega)
  · intro q hq i
    have h := (H'.clearance (Sum.inl q) (Finset.inl_mem_disjSum.mpr hq) i).symm
    exact h.mono_endpoints (fun j => ⟨(((hNest q hq).reindex e) j).1, (((hNest q hq).reindex e) j).2.2⟩)


end FixedRunParking.UnaryParkingConnectors
end ContinuousRectangleTilings

end

/-! Select the phased window and actual continuing boxes, build their
positive projected spine, and then execute the literal unary stage. -/

set_option autoImplicit false
set_option maxHeartbeats 13000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem TwoAxisCondition.exists_uniform_groupedUnaryProcessor_withStationary_four_p2mProof_b3c7e7fa1e36 {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimumPort minimumPhysical C : ℕ, 0 < minimumPort ∧ 0 < minimumPhysical ∧ 0 < C ∧ C ≤ (M : ℕ) ∧
    ∀ a : ℕ, minimumPhysical ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ capMinimum fineMinimum : ℕ, 0 < capMinimum ∧ 0 < fineMinimum ∧
    ∀ (rawBound minWidth pad : ℕ), minimumPort ≤ minWidth → capMinimum ≤ pad →
    ∃ moveGap depth mesh : Fin 3 → ℕ, ∃ fine : ℕ+,
    (M : ℕ) ∣ (fine : ℕ) ∧
    let growth := C + 2 * (fine : ℕ)
    let rim := 3 * (fine : ℕ) + (1 + growth)
    let clearance := max (unarySlotSourceClearance M C fine pad depth) (rim + growth)
    let separation := 1 + growth + growth
    let need (axis : Fin 3) := max C (max (mesh axis) (2 * (minWidth + (M : ℕ)) + moveGap axis))
    ∀ physicalBound nativeCount sourceCount : ℕ,
    ∃ guard width height : ℤ, 0 < guard ∧ 0 < width ∧ 0 < height ∧
    let srcGap := max (guard + (growth : ℤ)) (separation : ℤ)
    ∀ {ι κ σ : Type} {A : HalfOpenLatticeBox 3} {I : Finset ι}
      {source : ι → PeriodicMovieClip M movie} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
      {gap margin : ℕ} {start finish arrival : ℤ}
      (R : FixedRunParking M movie A I source J obstacle gap margin)
      (chron : LiteralMovieChronology start finish M) (hCount : chron.count = I.card)
      (D : FixedRunParking.UnaryParkingConnectors (P := P) R chron hCount arrival minWidth)
      (p : ↥I) (residue : Site 3) (active : Finset κ) (physical : Finset (Site 3))
      (fixed : Finset σ) (fixedClip : σ → PeriodicMovieClip M movie) (registered : σ → κ),
    let slot := chron.cell (FixedRunParking.unaryOrder I p.val)
    let axis := (source p.val).normal
    let moving := I.erase p.val
    let live := moving.disjSum fixed
    let activeClip := Sum.elim (R.state (FixedRunParking.unaryOrder I) (FixedRunParking.unaryOrder I p.val)) fixedClip
    let rawRod := fun q => (activeClip q).footprint
    let grouped := active.biUnion (fun i => (obstacle i).finsetCells)
    clearance ≤ margin → srcGap ≤ (gap : ℤ) →
    (∀ j, A.lower j ≤ A.upper j) →
    I.card + fixed.card ≤ sourceCount → active.card ≤ nativeCount → active ⊆ J →
    (∀ q ∈ I, (source q).footprint.IsNestedIn A) →
    (∀ q ∈ I, ∀ j, (C : ℤ) ≤
      (source q).footprint.upper j - (source q).footprint.lower j) →
    (∀ q ∈ I, let n := (source q).normal
      ((source q).footprint.lower n = A.lower n ∨ (source q).footprint.upper n = A.upper n) →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (source q).footprint.upper n - (source q).footprint.lower n) →
    (∀ q ∈ I, ∀ j ≠ (source q).normal, (minimumPort : ℤ) ≤
      (source q).footprint.upper j - (source q).footprint.lower j ∧
      (source q).footprint.upper j - (source q).footprint.lower j ≤ (rawBound : ℤ)) →
    (∀ q ∈ I, ∀ j ≠ (source q).normal, A.lower j + (clearance : ℤ) ≤ (source q).footprint.lower j ∧
      (source q).footprint.upper j + (clearance : ℤ) ≤ A.upper j) →
    (∀ q ∈ I, let n := (source q).normal
      ((source q).footprint.lower n = A.lower n ∨ (clearance : ℤ) ≤ (source q).footprint.lower n - A.lower n) ∧
      ((source q).footprint.upper n = A.upper n ∨ (clearance : ℤ) ≤ A.upper n - (source q).footprint.upper n)) →
    (∀ q ∈ I, let n := (source q).normal
      A.lower n < (source q).footprint.lower n ∨ (source q).footprint.upper n < A.upper n) →
    ((I : Set ι).Pairwise fun q u => (source q).footprint.SeparatedBy (source u).footprint (separation : ℤ)) →
    (∀ q ∈ I, ∀ j ∈ J, (source q).footprint.SeparatedBy (obstacle j) srcGap) →
    (∀ u ∈ fixed, StationaryUnaryRod A (fixedClip u) C rawBound clearance) →
    (∀ u ∈ fixed, let n := (fixedClip u).normal
      ((fixedClip u).footprint.lower n = A.lower n ∨ (fixedClip u).footprint.upper n = A.upper n) →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (fixedClip u).footprint.upper n - (fixedClip u).footprint.lower n) →
    (∀ u ∈ fixed, registered u ∈ J ∧ obstacle (registered u) = (fixedClip u).footprint) →
    ((fixed : Set σ).Pairwise fun u v => (fixedClip u).footprint.SeparatedBy (fixedClip v).footprint srcGap) →
    (∀ u ∈ fixed, ∀ j ∈ active, (fixedClip u).footprint.SeparatedBy (obstacle j) srcGap) →
    need axis ≤ slot.width →
    (height + 2 * ((pad : ℤ) + (M : ℤ))) ≤ A.upper axis - A.lower axis →
    (∀ j ≠ axis, max width (fine : ℤ) ≤ A.upper j - A.lower j) →
    (∀ i ∈ active, (obstacle i).IsNestedIn A) →
    (∀ i ∈ active, ∀ j, (minimumPhysical : ℤ) ≤ (obstacle i).upper j - (obstacle i).lower j ∧
      (obstacle i).upper j - (obstacle i).lower j ≤ (physicalBound : ℤ)) →
    (∀ i ∈ active, ∀ j, ((obstacle i).lower j = A.lower j ∨ guard ≤ (obstacle i).lower j - A.lower j) ∧
      ((obstacle i).upper j = A.upper j ∨ guard ≤ A.upper j - (obstacle i).upper j)) →
    ((active : Set κ).Pairwise fun i j => (obstacle i).SeparatedBy (obstacle j) guard) →
    physical ⊆ grouped →
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie) (grouped \ physical) →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (A.finsetCells \ physical) = 0 →
    FiniteRegionTiling P (extrudedRegion movie slot.lower slot.width
      (A.finsetCells \ (physical ∪ live.biUnion (fun q => (rawRod q).finsetCells))) \
      ((D.X p).incoming.movieCells ∪ (D.Y p).outgoing.movieCells)) := by
  obtain ⟨D₁, hD₁, initMove⟩ := hP.exists_uniformReservedUnaryParkingSlot_withStationary_four movie
  obtain ⟨D₂, _, initPhase⟩ := hP.exists_uniformPhaseSpines_four movie
  refine ⟨max D₁ D₂, hD₁.trans_le (le_max_left _ _), ?_⟩
  intro M hM hD
  obtain ⟨minPort, C, hPort, hC, hCM, initMove⟩ := initMove M hM ((le_max_left _ _).trans hD)
  obtain ⟨minPhysical, hPhys, initPhase⟩ := initPhase M hM ((le_max_right _ _).trans hD)
  refine ⟨minPort, minPhysical, C, hPort, hPhys, hC, hCM, ?_⟩
  intro a ha haM
  obtain ⟨capMin, fineMin, hCap, hFine, initPhase⟩ := initPhase a ha haM
  refine ⟨capMin, fineMin, hCap, hFine, ?_⟩
  intro rawBound minWidth pad hMin hPad
  let bound := max fineMin (max rawBound (minWidth + (M : ℕ)))
  have hBound : minWidth + (M : ℕ) ≤ bound := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨moveGap, depth, mesh, gm, _, hgm, hgmM, hgmFloor, reserve⟩ :=
    initMove bound rawBound minWidth pad hMin hBound
  let fine : ℕ+ := ⟨gm, hgm⟩
  have hFineFloor : fineMin ≤ (fine : ℕ) :=
    fineMinimum_le_sharedGrid fineMin bound M gm depth (le_max_left _ _) (fun axis => (hgmFloor axis).2)
  refine ⟨moveGap, depth, mesh, fine, hgmM, ?_⟩
  intro growth rim clearance separation need physicalBound nativeCount sourceCount
  let rodBound := rawBound + growth + growth
  obtain ⟨guard, width, height, hGuard, hWidth, hHeight, solve⟩ :=
    initPhase fine physicalBound rodBound (pad + (M : ℕ)) nativeCount (sourceCount + 2) (1 + growth) hFineFloor hgmM
  refine ⟨guard, width, height, hGuard, hWidth, hHeight, ?_⟩
  intro srcGap ι κ σ A I source J obstacle gap margin start finish arrival R chron hCount D p residue active physical fixed fixedClip registered
    slot axis moving live activeClip rawRod grouped hClearance hGap hOrder hSourceCount hNativeCount hActive
    hSourceNest hSourceSize hContactSource hSourceWidth hSourceWalls hNormal hNonspan hSourcePair hSourceOld
    hFixed hContactFixed hRegistered hFixedPair hFixedNative hSlot hHeightRoom hWidthRoom hNativeNest hNativeSize hNativeWalls hNativePair hPhysical hPatch hZero
  have hSep : (separation : ℤ) ≤ srcGap := le_max_right _ _
  have hSG : guard + (growth : ℤ) ≤ srcGap := le_max_left _ _
  have hNatGap : separation ≤ gap := Int.ofNat_le.mp (hSep.trans hGap)
  have hObstacle : ∀ q ∈ I, ∀ i ∈ J, (source q).footprint.SeparatedBy (obstacle i) (separation : ℤ) :=
    fun q hq i hi => (hSourceOld q hq i hi).weaken_gap hSep
  have hWindowRoom : 2 * ((pad : ℤ) + (M : ℤ)) < A.upper axis - A.lower axis := by
    omega
  have hWindowFine (j : Fin 3) (hj : j ≠ axis) : (gm : ℤ) ≤ A.upper j - A.lower j :=
    (le_max_right _ _).trans (hWidthRoom j hj)
  have hRawBound : rawBound ≤ bound := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨window, _, basePhase, _, _, _, E, hE, hExpansion, hGrid, _, hSizes, hShape, hPeriod,
    hEPair, _, _, close⟩ :=
    reserve R chron hCount D p residue active physical fixed fixedClip registered hClearance hNatGap hOrder
      hSourceNest hSourceSize hContactSource
      (fun q hq j hj => ⟨(hSourceWidth q hq j hj).1,
        (hSourceWidth q hq j hj).2.trans (Int.ofNat_le.mpr hRawBound)⟩)
      (fun q hq j hj => (hSourceWidth q hq j hj).2)
      hSourceWalls hNormal hNonspan hSourcePair hSlot hWindowRoom hWindowFine hActive hObstacle hPhysical hFixed hContactFixed hRegistered
      (fun {_} hu {_} hv hn => (hFixedPair hu hv hn).weaken_gap hSep)
      (fun u hu i hi => (hFixedNative u hu i hi).weaken_gap hSep)
  let helper : ι ⊕ σ → Fin 3 := fun q => if hq : q ∈ live then Classical.choose (hPeriod q hq) else 0
  have hHelper (q : ι ⊕ σ) (hq : q ∈ live) : helper q ≠ axis ∧
      (M : ℤ) ∣ (E q).upper (helper q) - (E q).lower (helper q) := by
    simpa only [helper, dif_pos hq] using Classical.choose_spec (hPeriod q hq)
  let endBox := fun b : Bool => if b then (R.parked p.val).footprint else (source p.val).footprint
  let e := phaseNativeCoordinates movie axis
  let boxes : ↥active → HalfOpenLatticeBox 3 := fun i => obstacle i.val
  have hGrouped : (Finset.univ.biUnion (fun i => (boxes i).finsetCells)) = grouped := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, grouped]
    exact ⟨fun ⟨i, hu⟩ => ⟨i.val, i.property, hu⟩, fun ⟨i, hi, hu⟩ => ⟨⟨i, hi⟩, hu⟩⟩
  have hGroupedIn : grouped ⊆ A.finsetCells := by
    intro u hu
    obtain ⟨i, hi, hu⟩ := Finset.mem_biUnion.mp hu
    exact (hNativeNest i hi).finsetCells_subset hu
  have hGuardLe : guard ≤ guard + (growth : ℤ) := le_add_of_nonneg_right (Int.natCast_nonneg _)
  have hOldEnd (i : κ) (hi : i ∈ active) (b : Bool) : (obstacle i).SeparatedBy (endBox b) guard := by
    cases b
    · exact (hSourceOld p.val p.property i (hActive hi)).symm.weaken_gap (hGuardLe.trans hSG)
    · exact (R.clears_obstacles p.val p.property i (hActive hi)).symm.weaken_gap (hGuardLe.trans (hSG.trans hGap))
  have hOldE (i : κ) (hi : i ∈ active) (q : ι ⊕ σ) (hq : q ∈ live) :
      (obstacle i).SeparatedBy (E q) guard := by
    cases q with
    | inl q =>
      have hqI : q ∈ I := Finset.mem_of_mem_erase (Finset.inl_mem_disjSum.mp hq)
      have h : (rawRod (.inl q)).SeparatedBy (obstacle i) (guard + (growth : ℤ)) := by
        by_cases hk : FixedRunParking.unaryOrder I q < FixedRunParking.unaryOrder I p.val
        · simpa only [rawRod, activeClip, Sum.elim_inl, FixedRunParking.state, if_pos hk] using
            (R.clears_obstacles q hqI i (hActive hi)).weaken_gap (hSG.trans hGap)
        · simpa only [rawRod, activeClip, Sum.elim_inl, FixedRunParking.state, if_neg hk] using
            (hSourceOld q hqI i (hActive hi)).weaken_gap hSG
      apply HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions (budgetB := 0) (budgetC := (growth : ℤ))
        (by simpa only [add_zero] using h.symm) (fun _ => ⟨sub_self _ |>.le, sub_self _ |>.le⟩)
      exact fun j => ⟨(hExpansion (.inl q) hq j).1.le, (hExpansion (.inl q) hq j).2.le⟩
    | inr q =>
      have h := ((hFixedNative q (Finset.inr_mem_disjSum.mp hq) i hi).weaken_gap hSG).symm
      apply HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions (budgetB := 0) (budgetC := (growth : ℤ))
        (by simpa only [add_zero] using h) (fun _ => ⟨sub_self _ |>.le, sub_self _ |>.le⟩)
      exact fun j => ⟨(hExpansion (.inr q) hq j).1.le, (hExpansion (.inr q) hq j).2.le⟩
  have hEndNest (b : Bool) : (endBox b).IsNestedIn A := by
    cases b
    · exact hSourceNest p.val p.property
    · exact R.nested p.val p.property
  have hEndWidth (b : Bool) (j : Fin 3) (hj : j ≠ axis) :
      (endBox b).upper j - (endBox b).lower j ≤ (rodBound : ℤ) := by
    have hl : (rawBound : ℤ) ≤ rodBound := by dsimp only [rodBound]; push_cast; omega
    have hh := ((hSourceWidth p.val p.property j hj).2).trans hl
    cases b
    · exact hh
    · change (R.parked p.val).footprint.upper j - (R.parked p.val).footprint.lower j ≤ _
      rw [R.parked_width]
      exact hh
  have hRim : rim ≤ clearance := (Nat.le_add_right _ _).trans (le_max_right _ _)
  have hEndWalls (b : Bool) (j : Fin 3) (hj : j ≠ axis) :
      A.lower j + (rim : ℤ) ≤ (endBox b).lower j ∧ (endBox b).upper j + (rim : ℤ) ≤ A.upper j := by
    cases b
    · have hh := hSourceWalls p.val p.property j hj
      have hl := Int.ofNat_le.mpr hRim
      exact ⟨(add_le_add_right hl _).trans hh.1, (add_le_add_right hl _).trans hh.2⟩
    · have hh := R.transverse_margin p.val p.property j hj
      have hl := Int.ofNat_le.mpr (hRim.trans hClearance)
      exact ⟨(add_le_add_right hl _).trans hh.1, (add_le_add_right hl _).trans hh.2⟩
  have hAway : Disjoint (live.biUnion fun q => (E q).finsetCells) grouped := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨q, hq, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨i, hi, hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.disjoint_left.mp ((hOldE i hi q hq).disjoint_finsetCells hGuard.le) hv hu
  have hPhaseSpan : height ≤ window.finish - window.start := by
    have hL := window.lowerDepth
    have hU := window.upperDepth
    change window.start - A.lower axis < _ at hL
    change A.upper axis - window.finish < _ at hU
    push_cast at hL hU
    omega
  have hSpineInput := projectedPhaseInputs_of_unaryForeign A boxes live E endBox axis e
    (phaseNativeCoordinates_zero movie axis) (fun q => (activeClip q).normal) helper window.start window.finish
    basePhase M gm minPhysical physicalBound rodBound (1 + growth) guard width height hOrder
    window.startInside window.finishInside (window.finishPhase.trans window.startPhase.symm) hPhaseSpan
    (fun j hj => (le_max_left _ _).trans (hWidthRoom j hj))
    (fun i => hNativeNest i.val i.property) (fun i => hNativeSize i.val i.property)
    (fun i => hNativeWalls i.val i.property)
    (fun {i j} hij => hNativePair i.property j.property (fun he => hij (Subtype.ext he)))
    (fun i q hq => hOldE i.val i.property q hq) (fun i b => hOldEnd i.val i.property b)
    (fun q hq => (hE q hq).2) hEndNest
    (fun q hq j hj => (hSizes q hq j hj).1) hEndWidth
    (fun q hq j hj => (hSizes q hq j hj).2) hEndWalls hHelper hEPair hGrid hShape
  have hBoxCount : Fintype.card ↥active ≤ nativeCount := by simpa only [Fintype.card_coe] using hNativeCount
  have hRodCount : live.card + 2 ≤ sourceCount + 2 := by
    change (moving.disjSum fixed).card + 2 ≤ _
    rw [Finset.card_disjSum]
    exact Nat.add_le_add_right ((Nat.add_le_add_right (Finset.card_le_card (Finset.erase_subset _ _)) _).trans hSourceCount) _
  have hSlotPos : 0 < slot.width := hC.trans_le ((le_max_left _ _).trans hSlot)
  exact FixedRunParking.UnaryParkingConnectors.tile_reserved_grouped_phase_withStationary hP hM D p window gm growth
    minPhysical capMin physicalBound rodBound nativeCount (sourceCount + 2) guard width height
    basePhase physical fixed fixedClip boxes E helper (solve axis) hSpineInput hBoxCount hRodCount hPad
    (hGrouped.symm ▸ hPhysical) (hGrouped.symm ▸ hGroupedIn) (hGrouped.symm ▸ hAway)
    (hGrouped.symm ▸ hPatch) hZero hSlotPos (fun q hq => (hE q hq).1) close

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_groupedUnaryProcessor_withStationary_four_p2mProof_b3c7e7fa1e36 := @ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_groupedUnaryProcessor_withStationary_four_p2mProof_b3c7e7fa1e36
