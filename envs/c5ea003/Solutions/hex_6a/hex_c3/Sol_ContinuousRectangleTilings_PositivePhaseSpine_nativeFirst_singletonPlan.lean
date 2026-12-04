-- Prove2me | solution 1 for ContinuousRectangleTilings.PositivePhaseSpine.nativeFirst_singletonPlan
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:55:58.751907+00:00
-- url     : https://prove2.me/submissions/d9b6beb0-a76d-4d06-8c2f-32d66abd0b6e

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Logic.Equiv.Fin.Basic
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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_23.hex_f4.Def_RectangleTilingsNativePhaseSliceReadback
import Definitions.hex_de.hex_18.Def_RectangleTilingsPrivateWrapper
import Definitions.hex_1c.hex_30.Def_RectangleTilingsPrivateColumnComb
import Definitions.hex_67.hex_c8.Def_RectangleTilingsNativeRegularEndpoints
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_e2.hex_04.Def_RectangleTilingsActualPhaseStationaryCatalogue
import Definitions.hex_d5.hex_90.Def_RectangleTilingsPhaseAxisRotation
import Definitions.hex_22.hex_91.Def_RectangleTilingsConstructedUnaryParkingSlot
import Definitions.hex_75.hex_69.Def_RectangleTilingsPositiveSelectedMixedSpine
import Definitions.hex_b7.hex_18.Def_RectangleTilingsReindexFiniteTiling
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_2b.hex_19.Def_RectangleTilingsSelectedLiteralPhaseWindow
import Definitions.hex_5b.hex_b3.Def_RectangleTilingsSingletonParkedPhaseSolver
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_1a.hex_bd.Def_RectangleTilingsProjectedGroupedSourceGuards
import Definitions.hex_b6.hex_cd.Def_RectangleTilingsPhaseMovieFirstProjection
import Definitions.hex_8f.hex_f5.Def_RectangleTilingsActualGroupedBlockData
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_16.hex_06.Def_RectangleTilingsSingleMovePhase
import Definitions.hex_04.hex_e2.Def_RectangleTilingsSingletonParkedCollectorBlocks
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_78.hex_21.Def_RectangleTilingsPhaseTerminalNormalMargins
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_65.hex_b8.Def_RectangleTilingsReindex
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_ad.hex_2d.Def_RectangleTilingsLiteralGroupedPhaseSolver
import Theorems.hex_1a.hex_3b.Thm_ContinuousRectangleTilings_PositivePhaseSpine_nativeFirst_singletonParkedBlocks

/-! Exact projected charge of a wrapper containing both processor caps. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings



theorem phaseCaps_partition (B : HalfOpenLatticeBox 3) (i : Fin 3) (lo hi : ℤ)
    (hL : B.lower i ≤ lo) (hM : lo ≤ hi) (hU : hi ≤ B.upper i) :
    let C := (B.axisSlab i lo hi).finsetCells
    Disjoint (phaseCapCells B i lo hi) C ∧ phaseCapCells B i lo hi ∪ C = B.finsetCells := by
  intro C
  have hLeft := B.axisSlab_finsetCells_disjoint i (B.lower i) lo hi
  have hRight := (B.axisSlab_finsetCells_disjoint i lo hi (B.upper i)).symm
  constructor
  · exact Finset.disjoint_union_left.mpr ⟨hLeft, hRight⟩
  · unfold phaseCapCells
    rw [Finset.union_right_comm]
    change ((B.axisSlab i (B.lower i) lo).finsetCells ∪ (B.axisSlab i lo hi).finsetCells) ∪
      (B.axisSlab i hi (B.upper i)).finsetCells = B.finsetCells
    rw [B.axisSlab_finsetCells_split i (B.lower i) lo hi hL hM,
      B.axisSlab_finsetCells_split i (B.lower i) hi (B.upper i) (hL.trans hM) hU,
      HalfOpenLatticeBox.axisSlab_eq_self]





end ContinuousRectangleTilings

end

/-! Reorder coordinates of a literal finite tiling and its geometry. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

variable {m n : ℕ}









theorem reindexRegion_sdiff (e : Fin m ≃ Fin n) (U V : Finset (Site n)) :
    reindexRegion e (U \ V) = reindexRegion e U \ reindexRegion e V := by
  ext u
  simp only [mem_reindexRegion, Finset.mem_sdiff]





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

/-! Assign exact absolute normal phases to the collector's scheduled slots. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings.PeriodicMovieClip

variable {M : ℕ+} {movie : Fin 4}





theorem phaseResidue_readback (X : PeriodicMovieClip M movie) :
    ((X.phaseResidue.val : ℕ) : ℤ) = X.normalStart % (M : ℤ) := by
  have hM : (0 : ℤ) < (M : ℤ) := by exact_mod_cast M.pos
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ hM.ne')

theorem phaseGroup_eq_iff (X : PeriodicMovieClip M movie) (r : CollectorPhaseGroup M) :
    X.phaseGroup = r ↔ X.axis = movie.succAbove r.1 ∧ X.normalStart ≡ (r.2.val : ℤ) [ZMOD (M : ℤ)] := by
  have hrLo : (0 : ℤ) ≤ r.2.val := Int.natCast_nonneg _
  have hrHi : (r.2.val : ℤ) < (M : ℤ) := Int.ofNat_lt.mpr r.2.isLt
  have hMod : (r.2.val : ℤ) % (M : ℤ) = (r.2.val : ℤ) := Int.emod_eq_of_lt hrLo hrHi
  constructor
  · intro h
    have ha : X.normal = r.1 := congrArg Prod.fst h
    have hp : X.phaseResidue = r.2 := congrArg Prod.snd h
    refine ⟨congrArg movie.succAbove ha, ?_⟩
    change X.normalStart % (M : ℤ) = (r.2.val : ℤ) % (M : ℤ)
    rw [hMod, ← X.phaseResidue_readback, hp]
  · rintro ⟨ha, hp⟩
    apply Prod.ext
    · exact Fin.succAbove_right_injective ha
    · apply Fin.ext
      apply Int.ofNat_inj.mp
      change ((X.phaseResidue.val : ℕ) : ℤ) = (r.2.val : ℤ)
      rw [X.phaseResidue_readback]
      rw [← hMod]
      exact hp



end ContinuousRectangleTilings.PeriodicMovieClip

end

/-! Select the literal normal window for a collector slot. A terminal that
retains its original endpoint margins lies in the central slab, including
when it meets an outer wall in its own normal direction. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



namespace SelectedLiteralPhaseWindow

variable {M : ℕ+} {A : HalfOpenLatticeBox 3} {r : CollectorPhaseGroup M} {pad : ℕ}



theorem ordered (W : SelectedLiteralPhaseWindow A r pad) : W.start ≤ W.finish := by
  unfold finish
  omega



theorem terminalFilter_eq (W : SelectedLiteralPhaseWindow A r pad) {ι : Type} {movie : Fin 4}
    (S : Finset ι) (X : ι → PeriodicMovieClip M movie) :
    S.filter (fun p => (X p).axis = movie.succAbove r.1 ∧ (X p).normalStart ≡ W.start [ZMOD (M : ℤ)]) =
      S.filter (fun p => (X p).phaseGroup = r) := by
  ext p
  simp only [Finset.mem_filter, PeriodicMovieClip.phaseGroup_eq_iff]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h => h.trans W.startPhase, fun h => h.trans W.startPhase.symm⟩

theorem terminal_fits (W : SelectedLiteralPhaseWindow A r pad) {ι : Type} {movie : Fin 4}
    (time : ℤ) (height : ℕ) (S : Finset ι) (X : ι → PeriodicMovieClip M movie)
    (middle padded : Finset (Site 3))
    (hRoom : ∀ p ∈ S, (X p).footprint.IsNestedIn A ∧ time ≤ (X p).start ∧
      (X p).start + ((X p).width : ℤ) ≤ time + (height : ℤ))
    (hWalls : ∀ p ∈ S, (X p).NormalWallMargins (extrudedBox movie time height A) (pad + (M : ℕ)))
    (hMiddle : ∀ p ∈ S, (X p).phaseGroup = r → Disjoint (X p).footprint.finsetCells middle)
    (hPadded : ∀ p ∈ S, (X p).phaseGroup = r → Disjoint (X p).footprint.finsetCells padded) :
    (S.filter (fun p => (X p).axis = movie.succAbove r.1 ∧ (X p).normalStart ≡ W.start [ZMOD (M : ℤ)])).biUnion
      (fun p => extrudedRegion movie (X p).start (X p).width (X p).footprint.finsetCells) ⊆
        extrudedRegion movie time height (A.finsetCells \ ((phaseCapCells A r.1 W.start W.finish ∪ middle) ∪ padded)) := by
  rw [W.terminalFilter_eq S X]
  intro u hu
  obtain ⟨p, hp, hClip⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨hp, hGroup⟩ := Finset.mem_filter.mp hp
  obtain ⟨hNest, hStart, hEnd⟩ := hRoom p hp
  obtain ⟨hTimeLo, hTimeHi, hFoot⟩ := (mem_extrudedRegion _ _ _ _ u).mp hClip
  obtain ⟨hCutLo, hCutHi⟩ := W.retains time height (X p) hGroup (hWalls p hp)
  have hNormal : (X p).normal = r.1 := congrArg Prod.fst hGroup
  have hCut : (X p).normalStart + ((X p).normalLength : ℤ) = (X p).footprint.upper r.1 := by
    rw [(X p).normalLength_cast, add_sub_cancel, hNormal]
  rw [hCut] at hCutHi
  have hCenter : movie.removeNth u ∈ (A.axisSlab r.1 W.start W.finish).finsetCells := by
    apply ((A.axisSlab r.1 W.start W.finish).mem_finsetCells_iff _).mpr
    intro j
    have hA := (A.mem_finsetCells_iff _).mp (hNest.finsetCells_subset hFoot) j
    by_cases hj : j = r.1
    · subst j
      have hF := ((X p).footprint.mem_finsetCells_iff _).mp hFoot r.1
      have hLow : W.start ≤ (X p).footprint.lower r.1 := by
        simpa only [PeriodicMovieClip.normalStart, hNormal] using hCutLo
      simpa only [HalfOpenLatticeBox.axisSlab, Function.update_self] using
        (And.intro (hLow.trans hF.1) (hF.2.trans_le hCutHi))
    · simpa only [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hA
  refine (mem_extrudedRegion _ _ _ _ u).mpr
    ⟨hStart.trans hTimeLo, hTimeHi.trans_le hEnd, Finset.mem_sdiff.mpr ⟨hNest.finsetCells_subset hFoot, ?_⟩⟩
  intro h
  rcases Finset.mem_union.mp h with hc | hpad
  · rcases Finset.mem_union.mp hc with hc | hmid
    · exact (Finset.disjoint_left.mp
        (phaseCaps_partition A r.1 W.start W.finish W.startInside W.ordered W.finishInside).1) hc hCenter
    · exact (Finset.disjoint_left.mp (hMiddle p hp hGroup)) hFoot hmid
  · exact (Finset.disjoint_left.mp (hPadded p hp hGroup)) hFoot hpad

end SelectedLiteralPhaseWindow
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

/-! The native normal-zero construction uses the literal lateral order
of the movie processor. Its planar paths lift to the exact slot products. -/

set_option autoImplicit false
set_option maxHeartbeats 4900000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes
open scoped Classical











theorem phaseNativeFirst_normal_lower_upper (R : HalfOpenLatticeBox 3) (axis : Fin 3) (f : Fin 2 ≃ Fin 2) :
    (R.reindex (phaseNativeFirstEquiv axis f).symm).lower axis = R.lower 0 ∧
      (R.reindex (phaseNativeFirstEquiv axis f).symm).upper axis = R.upper 0 := by
  have he := (phaseNativeFirstEquiv axis f).symm_apply_apply 0
  rw [phaseNativeFirstEquiv_zero] at he
  exact ⟨congrArg R.lower he, congrArg R.upper he⟩



end ContinuousRectangleTilings

end

/-! Embed the same positive normal-first spine into every actual target
block.  Its original slice paths, literal fine cuts and positive wrapper
are transported without changing any physical box or projected owner.
-/

set_option autoImplicit false
set_option maxHeartbeats 9500000
noncomputable section

namespace ContinuousRectangleTilings
open scoped Classical



theorem PositivePhaseSpine.nativeFirst_positive_readback
    {Q : Finset (Box 3)} (axis : Fin 3) (f : Fin 2 ≃ Fin 2) (A : HalfOpenLatticeBox 3)
    (lo hi : ℤ) (M fine : ℕ) (physical outside : Finset (Site 3)) :
    let e := phaseNativeFirstEquiv axis f
    let normalized := A.reindex e
    ∀ {ν : Type} [Fintype ν] (F : ν → HalfOpenLatticeBox 3),
    PositivePhaseSpine (reindexPalette e Q) normalized lo hi M fine normalized.lower
      (reindexRegion e physical) (reindexRegion e outside) F →
    FiniteRegionTiling Q
      (((phaseCapCells A axis lo hi ∪ Finset.univ.biUnion (fun p => ((F p).reindex e.symm).finsetCells)) \ physical) \ outside) := by
  intro e normalized ν inst F S
  have h := S.positive.reindex e.symm
  rw [reindexPalette_symm_reindex] at h
  have hInverse : normalized.reindex e.symm = A := by
    apply HalfOpenLatticeBox.ext <;> funext j
    all_goals simp only [normalized, HalfOpenLatticeBox.reindex, reindexSite_apply, Equiv.apply_symm_apply]
  have hCaps : reindexRegion e.symm (phaseCapCells normalized 0 lo hi) = phaseCapCells A axis lo hi := by
    rw [phaseCaps_reindex, hInverse]
    change phaseCapCells A (e 0) lo hi = _
    rw [phaseNativeFirstEquiv_zero]
  rw [reindexRegion_sdiff, reindexRegion_sdiff, reindexRegion_union, hCaps,
    reindexRegion_symm_reindex, reindexRegion_symm_reindex, reindexRegion_biUnion] at h
  simp_rw [← HalfOpenLatticeBox.reindex_finsetCells] at h
  exact h

end ContinuousRectangleTilings

end

/-! Recover the original literal physical owners and phased native
boxes from the positive normal-first spine.
-/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings
open scoped Classical

theorem PositivePhaseSpine.nativeFirst_literalMetadata
    {Q : Finset (Box 3)} (axis : Fin 3) (f : Fin 2 ≃ Fin 2) (A : HalfOpenLatticeBox 3)
    (lo hi : ℤ) (M fine : ℕ) (physical outside : Finset (Site 3)) :
    let e := phaseNativeFirstEquiv axis f
    let normalized := A.reindex e
    ∀ {ν : Type} [Fintype ν] (F : ν → HalfOpenLatticeBox 3),
    PositivePhaseSpine Q normalized lo hi M fine normalized.lower
      (reindexRegion e physical) outside F →
    let native := fun p => (F p).reindex e.symm
    (∀ p, (native p).IsNestedIn (A.axisSlab axis lo hi) ∧
      (native p).lower axis ≡ lo [ZMOD (M : ℤ)] ∧ (native p).upper axis ≡ lo [ZMOD (M : ℤ)]) ∧
      physical ⊆ phaseCapCells A axis lo hi ∪ Finset.univ.biUnion (fun p => (native p).finsetCells) ∧
      physical ⊆ A.finsetCells := by
  intro e normalized ν inst F S native
  have hInverse : normalized.reindex e.symm = A := by
    apply HalfOpenLatticeBox.ext <;> funext j
    all_goals simp only [normalized, HalfOpenLatticeBox.reindex, reindexSite_apply, Equiv.apply_symm_apply]
  have hCaps : reindexRegion e.symm (phaseCapCells normalized 0 lo hi) = phaseCapCells A axis lo hi := by
    rw [phaseCaps_reindex, hInverse]
    change phaseCapCells A (e 0) lo hi = _
    rw [phaseNativeFirstEquiv_zero]
  have subset_reindex {U V : Finset (Site 3)} (h : U ⊆ V) : reindexRegion e.symm U ⊆ reindexRegion e.symm V := by
    intro u hu
    rw [mem_reindexRegion] at hu ⊢
    exact h hu
  refine ⟨?_, ?_, ?_⟩
  · intro p
    have hn := (S.normal p).1.reindex e.symm
    have hSlab : (normalized.axisSlab 0 lo hi).reindex e.symm = A.axisSlab axis lo hi := by
      rw [HalfOpenLatticeBox.reindex_axisSlab, hInverse]
      change A.axisSlab (e 0) lo hi = _
      rw [phaseNativeFirstEquiv_zero]
    rw [hSlab] at hn
    have hPhase := (S.normal p).2
    have hNormal := phaseNativeFirst_normal_lower_upper (F p) axis f
    exact ⟨hn, hNormal.1.symm ▸ hPhase.1, hNormal.2.symm ▸ hPhase.2⟩
  · have h := subset_reindex S.physicalInWrapper
    rw [reindexRegion_symm_reindex, reindexRegion_union, hCaps, reindexRegion_biUnion] at h
    simp_rw [← HalfOpenLatticeBox.reindex_finsetCells] at h
    exact h
  · have h := subset_reindex S.physicalInAmbient
    rw [reindexRegion_symm_reindex, ← HalfOpenLatticeBox.reindex_finsetCells, hInverse] at h
    exact h

end ContinuousRectangleTilings

end

/-! Assemble the actual singleton parked collector plan from a positive
normalized spine.  Native topology, regular grids, original physical
ownership and the positive native cap-and-middle complement are all
read from that same spine; no projected filler is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 16000000
noncomputable section

namespace ContinuousRectangleTilings
open scoped Classical

theorem PositivePhaseSpine.nativeFirst_singletonPlan_p2mProof_d12e250402ee
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (A : HalfOpenLatticeBox 3) (r : CollectorPhaseGroup M) (pad : ℕ)
    (window : SelectedLiteralPhaseWindow A r pad) (time : ℤ)
    (height minimum nativeCount carrierCount oldBound oldClear C mesh fine : ℕ)
    (hC : 0 < C) (hFine : 0 < fine) (hDiv : C ∣ fine)
    (hTime : ((2 * mesh + 6 * C + 1 : ℕ) : ℤ) ≤ height)
    (hLateral : ∀ j ≠ r.1, ((5 * mesh + 8 * C : ℕ) : ℤ) ≤ A.upper j - A.lower j)
    (hA : ∀ j, A.lower j ≤ A.upper j) :
    let eMovie := phaseMovieFirstEquiv movie r.1
    let f := phaseLateralEquiv movie r.1 eMovie (phaseMovieFirstEquiv_spec movie r.1)
    let e := phaseNativeFirstEquiv r.1 f
    let normalized := A.reindex e
    ∀ {ν ε τ : Type} [Fintype ν] (F : ν → HalfOpenLatticeBox 3)
      (physical raw : Finset (Site 3)) (J : Finset ε) (E : ε → HalfOpenLatticeBox 3)
      (S : Finset τ) (clip : τ → PeriodicMovieClip M movie) (upper : τ → Bool),
    let native := fun p => (F p).reindex e.symm
    let padded := J.biUnion fun p => (E p).finsetCells
    PositivePhaseSpine (reindexPalette e (deleteAxisPalette P movie)) normalized
      window.start window.finish M fine normalized.lower (reindexRegion e physical) (reindexRegion e padded) F →
    (∀ p ∈ J, (E p).IsNestedIn A ∧
      max window.start ((E p).lower r.1) ≡ window.start [ZMOD (M : ℤ)] ∧
      min window.finish ((E p).upper r.1) ≡ window.start [ZMOD (M : ℤ)] ∧
      ∃ j ≠ r.1, (M : ℤ) ∣ (E p).upper j - (E p).lower j) →
    (∀ p ∈ J, (E p).IsNestedIn A ∧
      (∀ j ≠ r.1, (C : ℤ) ≤ (E p).upper j - (E p).lower j) ∧
      (∀ j ≠ r.1, ((E p).lower j = A.lower j ∨ 4 * (C : ℤ) ≤ (E p).lower j - A.lower j) ∧
        ((E p).upper j = A.upper j ∨ 4 * (C : ℤ) ≤ A.upper j - (E p).upper j)) ∧
      (∀ j ≠ r.1, A.lower j < (E p).lower j ∨ (E p).upper j < A.upper j)) →
    ((J : Set ε).Pairwise fun p q => (E p).SeparatedBy (E q) (6 * (C : ℤ) + 1)) →
    (∀ p ∈ J, ∀ q, (E p).SeparatedBy (native q) (3 * (C : ℤ) + 1)) →
    (∀ p ∈ S, (clip p).footprint.IsNestedIn A ∧
      (time ≤ (clip p).start ∧ (clip p).start + ((clip p).width : ℤ) ≤ time + (height : ℤ)) ∧
      (if upper p then (clip p).start + ((clip p).width : ℤ) = time + (height : ℤ) else (clip p).start = time) ∧
      (minimum ≤ (clip p).width ∧ (clip p).width ≤ oldBound) ∧
      (∀ j ≠ (clip p).normal, (minimum : ℤ) ≤ (clip p).footprint.upper j - (clip p).footprint.lower j ∧
        (clip p).footprint.upper j - (clip p).footprint.lower j ≤ (oldBound : ℤ)) ∧
      (∀ j ≠ (clip p).normal, A.lower j + (oldClear : ℤ) ≤ (clip p).footprint.lower j ∧
        (clip p).footprint.upper j + (oldClear : ℤ) ≤ A.upper j)) →
    (∀ p ∈ S, (clip p).NormalWallMargins (extrudedBox movie time height A) (pad + (M : ℕ))) →
    ((S : Set τ).Pairwise fun p q => upper p = upper q →
      (clip p).footprint.SeparatedBy (clip q).footprint
        (6 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ) + (oldClear : ℤ))) →
    (∀ p ∈ S, ∀ q ∈ J, (clip p).footprint.SeparatedBy (E q)
      (3 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ))) →
    (∀ p ∈ S, ∀ q, (clip p).footprint.SeparatedBy (native q)
      (3 * (mesh : ℤ) + 3 * (C : ℤ) + 1 + (oldClear : ℤ))) →
    finiteRegionCharge (deleteAxisPalette P movie) (A.finsetCells \ physical) = 0 →
    (∀ p ∈ J, Disjoint physical (E p).finsetCells) → raw ⊆ padded →
    FiniteRegionTiling P (extrudedRegion movie time height (padded \ raw)) →
    Fintype.card ν ≤ nativeCount → J.card + S.card ≤ carrierCount →
    SingletonParkedPhasePlan P M movie r.1 A time height window.start window.n
      Finset.univ native J E physical raw S clip upper minimum nativeCount carrierCount oldBound oldClear C mesh ∧
    FiniteRegionTiling (deleteAxisPalette P movie)
      (((phaseCapCells A r.1 window.start window.finish ∪
        Finset.univ.biUnion (fun p => (native p).finsetCells)) \ physical) \ padded) := by
  intro eMovie f e normalized ν ε τ inst F physical raw J E S clip upper native padded
    spine hEPhase hE hEPair hENative hClip hWalls hClipPair hClipE hClipNative hCharge hPhysicalE hRaw hShell hNativeCount hCarrierCount
  obtain ⟨hNative, hPhysical, hPhysicalA⟩ := PositivePhaseSpine.nativeFirst_literalMetadata r.1 f A
    window.start window.finish M fine physical (reindexRegion e padded) F spine
  have hWrap := PositivePhaseSpine.nativeFirst_positive_readback r.1 f A window.start window.finish
    M fine physical padded F spine
  have hM3 (R : Box 3) (hR : R ∈ deleteAxisPalette P movie) (j : Fin 3) : (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hR
    exact hM T hT (movie.succAbove j)
  have hNativeCharge := (hP.deleteAxisPalette movie).phaseAlignedBoxUnion_charge_zero_three M hM3
    Finset.univ native r.1 window.start (fun p _ => (hNative p).2)
  have hMidE : Disjoint (Finset.univ.biUnion fun p => (native p).finsetCells) padded := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨p, hp, hE⟩ := Finset.mem_biUnion.mp hv
    exact Finset.disjoint_left.mp ((hENative p hp q).disjoint_finsetCells (by positivity)) hE hq
  have hPhysE : Disjoint physical padded := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.disjoint_left.mp (hPhysicalE p hp) hu hv
  have hTerminalMid (p : τ) (hp : p ∈ S) :
      Disjoint (clip p).footprint.finsetCells (Finset.univ.biUnion fun q => (native q).finsetCells) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨q, _, hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.disjoint_left.mp ((hClipNative p hp q).disjoint_finsetCells (by positivity)) hu hv
  have hTerminalE (p : τ) (hp : p ∈ S) : Disjoint (clip p).footprint.finsetCells padded := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.disjoint_left.mp ((hClipE p hp q hq).disjoint_finsetCells (by positivity)) hu hv
  have hFits := window.terminal_fits time height S clip
    (Finset.univ.biUnion fun p => (native p).finsetCells) padded
    (fun p hp => ⟨(hClip p hp).1, (hClip p hp).2.1⟩) hWalls
    (fun p hp _ => hTerminalMid p hp) (fun p hp _ => hTerminalE p hp)
  have hBlocks := PositivePhaseSpine.nativeFirst_singletonParkedBlocks movie r.1 A window.start time M window.n
    height minimum oldBound oldClear C mesh fine hC hFine hDiv hTime hLateral F
    (reindexRegion e physical) (reindexRegion e padded) J E S clip upper spine
    hE hEPair hENative hClip hClipPair hClipE hClipNative
  refine ⟨{
    start_inside := window.startInside
    finish_inside := window.finishInside
    ordered := hA
    native := fun p _ => hNative p
    native_charge := hNativeCharge
    physical_wrapper := hPhysical
    physical_inside := hPhysicalA
    ambient_charge := hCharge
    physical_foreign := hPhysE
    foreign := hEPhase
    foreign_pair := fun p hp q hq hne => (hEPair hp hq hne).disjoint_finsetCells (by positivity)
    middle_foreign := hMidE
    terminal_fits := hFits
    raw_subset := hRaw
    shell := hShell
    native_count := by simpa only [Finset.card_univ] using hNativeCount
    carrier_count := hCarrierCount
    blocks := hBlocks }, hWrap⟩

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.PositivePhaseSpine.nativeFirst_singletonPlan_p2mProof_d12e250402ee := @ContinuousRectangleTilings.PositivePhaseSpine.nativeFirst_singletonPlan_p2mProof_d12e250402ee
