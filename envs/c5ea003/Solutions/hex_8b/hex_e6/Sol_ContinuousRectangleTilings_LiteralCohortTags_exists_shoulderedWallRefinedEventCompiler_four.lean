-- Prove2me | solution 1 for ContinuousRectangleTilings.LiteralCohortTags.exists_shoulderedWallRefinedEventCompiler_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:48:40.789228+00:00
-- url     : https://prove2.me/submissions/8d547a7b-96e3-4e19-acb4-502398b8b1e9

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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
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
import Definitions.hex_fc.hex_f1.Def_RectangleTilingsGuardNeighborhood
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_6a.hex_5c.Def_RectangleTilingsLiteralCohortArrayStage
import Definitions.hex_43.hex_cf.Def_RectangleTilingsArrayTimeReversal
import Definitions.hex_85.hex_cb.Def_RectangleTilingsGroupedArrayConverters
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_e8.hex_b6.Def_RectangleTilingsOrdinarySourceFarMargin
import Definitions.hex_b5.hex_54.Def_RectangleTilingsEventBands
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_88.hex_c6.Def_RectangleTilingsCohortPhysicalOverlay
import Definitions.hex_5d.hex_09.Def_RectangleTilingsStationaryEnclosureAnnuli
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_35.hex_ef.Def_RectangleTilingsNativePathContacts
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_e6.hex_50.Def_RectangleTilingsNativeCoreDeliveryChart
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_8b.hex_93.Def_RectangleTilingsStartingCollarStage
import Definitions.hex_a4.hex_6e.Def_RectangleTilingsLiteralStageLimits
import Definitions.hex_28.hex_7b.Def_RectangleTilingsStartingCutPartition
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_d3.hex_17.Def_RectangleTilingsWallCompiledLiteralCohorts
import Definitions.hex_f8.hex_59.Def_RectangleTilingsWallStartingStage
import Definitions.hex_b4.hex_25.Def_RectangleTilingsStartingCollarPieceWidths
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_30.hex_27.Def_RectangleTilingsShoulderedUpperPrimitives
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_88.hex_2c.Def_RectangleTilingsLiteralCohortConverter
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_ed.hex_4d.Def_RectangleTilingsTwoAxisBands
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_93.hex_4d.Def_RectangleTilingsFixedWindowExportSelectors
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Theorems.hex_00.hex_7b.Thm_ContinuousRectangleTilings_StartingColumnCollar_exists_wallDirectStartingStage_from_selectedWidths_four
import Theorems.hex_b1.hex_cf.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_shoulderedLiteralCohortCompiler_four
import Theorems.hex_fc.hex_db.Thm_ContinuousRectangleTilings_LiteralCohortTags_physicalBand_punctures_prefill_eq_cohortPrefixes_parked
import Theorems.hex_2a.hex_e5.Thm_ContinuousRectangleTilings_LiteralCohortStageCertificate_assemble_arrayStage_with_readback

/-!
# Literal four-dimensional event prefixes

Starting columns contribute the complement of their footprint in a
neutral work carrier. Ending columns contribute their actual footprint.
The two contributions balance independently at every exact endpoint.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators



/-- A work carrier below a hole and the physical hole together form two
prefixes. The shorter prefix is over the carrier minus the hole footprint.
Taking the longer prefix to the top also gives the starting-column rule. -/
theorem interiorEvent_prefixes (i : Fin 4) (start : ℤ) (front len : ℕ)
    (F C : Finset (Site 3)) (hF : F ⊆ C) :
    let lower := extrudedRegion i start front C
    let hole := extrudedRegion i (start + (front : ℤ)) len F
    let short := extrudedRegion i start front (C \ F)
    let long := extrudedRegion i start (front + len) F
    Disjoint lower hole ∧ Disjoint short long ∧ lower ∪ hole = short ∪ long := by
  classical
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro u hl hh
    have h₁ := (mem_extrudedRegion _ _ _ _ _).mp hl
    have h₂ := (mem_extrudedRegion _ _ _ _ _).mp hh
    omega
  · apply Finset.disjoint_left.mpr
    intro u hs hl
    have h₁ := (mem_extrudedRegion _ _ _ _ _).mp hs
    have h₂ := (mem_extrudedRegion _ _ _ _ _).mp hl
    exact (Finset.mem_sdiff.mp h₁.2.2).2 h₂.2.2
  · ext u
    simp only [Finset.mem_union, mem_extrudedRegion, Nat.cast_add, Finset.mem_sdiff]
    constructor
    · rintro (⟨hlo, hhi, hc⟩ | ⟨hlo, hhi, hf⟩)
      · by_cases hmem : Fin.removeNth i u ∈ F
        · exact Or.inr ⟨hlo, by omega, hmem⟩
        · exact Or.inl ⟨hlo, hhi, hc, hmem⟩
      · exact Or.inr ⟨by omega, by omega, hf⟩
    · rintro (⟨hlo, hhi, hc, _⟩ | ⟨hlo, hhi, hf⟩)
      · exact Or.inl ⟨hlo, hhi, hc⟩
      · by_cases ht : u i < start + (front : ℤ)
        · exact Or.inl ⟨hlo, ht, hF hf⟩
        · exact Or.inr ⟨by omega, by omega, hf⟩





end ContinuousRectangleTilings

/-!
# Positive pieces of the network prefix converter

The network and room cells use two periodic base sides. The exterior
uses a positive projected tiling through the whole periodic height.
All overlays preserve the literal prefix, tail, and export sets.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- One threshold works for all transport and unrestricted base axes.
The literal prefix height need only exceed the threshold. -/
theorem TwoAxisCondition.exists_networkPrefixPrism_threshold_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ) (_hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M)
      (i : Fin 4) (free : Fin 3) (B : HalfOpenLatticeBox 3) (start : ℤ) (front : ℕ),
      C ≤ front → (C : ℤ) ≤ B.upper free - B.lower free →
      (∀ j, B.lower j ≤ B.upper j) →
      (∀ j ≠ free, (M : ℤ) ∣ B.upper j - B.lower j) →
      FiniteRegionTiling P (extrudedRegion i start front B.finsetCells) := by
  classical
  have hLocal (s : Fin 4 × Fin 3) := hP.exists_twoAxisBandTiling_threshold
    (i := s.1) (j := s.1.succAbove s.2) (Fin.succAbove_ne _ _).symm
  choose cut hFill using hLocal
  let C := (Finset.univ.sup cut) + 1
  refine ⟨C, by dsimp [C]; omega, ?_⟩
  intro M hM i free B start front hFront hFree hB hPeriodic
  have hc : cut (i, free) ≤ C :=
    (Finset.le_sup (f := cut) (Finset.mem_univ (i, free))).trans (Nat.le_add_right _ _)
  rw [extrudedRegion_box]
  apply hFill (i, free) (extrudedBox i start front B)
  · simpa only [extrudedBox_normal_lower, extrudedBox_normal_upper, add_sub_cancel_left] using
      Int.ofNat_le.mpr (hc.trans hFront)
  · simpa only [extrudedBox_transverse_lower, extrudedBox_transverse_upper] using
      (Int.ofNat_le.mpr hc).trans hFree
  · exact extrudedBox_ordered i start front B hB
  · intro R hR k hki hkj
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
    have hj : j ≠ free := fun h => hkj (congrArg i.succAbove h)
    rw [extrudedBox_transverse_lower, extrudedBox_transverse_upper]
    exact (Int.natCast_dvd_natCast.mpr (hM R hR (i.succAbove j))).trans (hPeriodic j hj)























end ContinuousRectangleTilings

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



















private theorem openCornerRect_ordered (anchor : Site 3) (reverse : Fin 3 → Bool)
    (x₁ x₂ y₁ y₂ z₁ z₂ : ℤ) (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (hz : z₁ ≤ z₂) :
    ∀ j, (openCornerRect anchor reverse x₁ x₂ y₁ y₂ z₁ z₂).lower j ≤
      (openCornerRect anchor reverse x₁ x₂ y₁ y₂ z₁ z₂).upper j := by
  intro j
  apply sub_nonneg.mp
  rw [openCornerRect_width]
  fin_cases j
  · exact sub_nonneg.mpr hx
  · exact sub_nonneg.mpr hy
  · exact sub_nonneg.mpr hz





/-- The actual two-periodic-side carrier tiles below the event. Its
union with the physical hole is exactly the two disjoint input prefixes. -/
theorem TwoAxisCondition.exists_openCornerOverlay_threshold_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
      (i : Fin 4) (anchor : Site 3) (reverse : Fin 3 → Bool) (f L : Fin 3 → ℕ)
      (start : ℤ) (front len : ℕ),
      (∀ j, f j ≤ L j) → (∀ j, (M : ℕ) ∣ L j) → C ≤ f 0 → (front = 0 ∨ C ≤ front) →
      let A := openCornerArenas anchor reverse f L
      let below := extrudedRegion i start front A.carrier.finsetCells
      let physicalHole := extrudedRegion i (start + (front : ℤ)) len A.footprint.finsetCells
      let gPrefix := extrudedRegion i start front A.gTerminal
      let fPrefix := extrudedRegion i start (front + len) A.footprint.finsetCells
      FiniteRegionTiling P below ∧ Disjoint below physicalHole ∧ Disjoint gPrefix fPrefix ∧
        below ∪ physicalHole = gPrefix ∪ fPrefix := by
  obtain ⟨C, hC, hFill⟩ := hP.exists_networkPrefixPrism_threshold_four
  refine ⟨C, hC, ?_⟩
  intro M hM i anchor reverse f L start front len hL hDiv hx hFront
  let A := openCornerArenas anchor reverse f L
  let B := openCornerRect anchor reverse 0 (f 0) 0 (L 1) 0 (L 2)
  have hPart : A.Partitions := openCornerArenas_partitions anchor reverse f L hL
  have hTile : FiniteRegionTiling P (extrudedRegion i start front A.carrier.finsetCells) := by
    rcases hFront with he | hfront
    · subst front
      have hEmpty : extrudedRegion i start 0 A.carrier.finsetCells = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro u hu
        obtain ⟨hl, hh, _⟩ := (mem_extrudedRegion _ _ _ _ u).mp hu
        simp only [Nat.cast_zero, add_zero] at hh
        exact (not_lt_of_ge hl) hh
      rw [hEmpty]
      exact FiniteRegionTiling.empty P
    · apply hFill M hM i 0 B start front hfront
      · dsimp only [B]
        rw [openCornerRect_width]
        simpa only [Matrix.cons_val_zero, sub_zero] using Int.ofNat_le.mpr hx
      · exact openCornerRect_ordered _ _ _ _ _ _ _ _ (Int.natCast_nonneg _)
          (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      · intro j hj
        dsimp only [B]
        rw [openCornerRect_width]
        fin_cases j
        · exact (hj rfl).elim
        · simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero] using
            Int.natCast_dvd_natCast.mpr (hDiv 1)
        · simpa only [Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero] using
            Int.natCast_dvd_natCast.mpr (hDiv 2)
  obtain ⟨hDisj, hSplit, hEq⟩ := interiorEvent_prefixes i start front len
    A.footprint.finsetCells A.carrier.finsetCells hPart.footprint_inCarrier
  rw [← hPart.gTerminal_eq] at hSplit hEq
  exact ⟨hTile, hDisj, hSplit, hEq⟩





























end ContinuousRectangleTilings

end

/-! Reconstruct the original punctures from the literal F/G event cuts. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace ContinuousRectangleTilings



namespace LiteralCohortTags

variable {ι : Type}

















/-- Positively fill the actual starting carriers below their original
physical cuts. Carrier and stage margins precede the endpoint positions. -/
theorem exists_positivePhysicalBandPrefill_four {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M : ℕ+) (i : Fin 4) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ D : ℕ, 0 < D ∧ ∀ {ι : Type} (S : Finset ι) (start : ℤ) (H : ℕ)
      (level : ι → ℤ) (len : ι → ℕ) (anchor : ι → Site 3) (reverse : ι → Fin 3 → Bool)
      (f L : ι → Fin 3 → ℕ) (ambient : Finset (Site 3)),
      let A := fun t => openCornerArenas (anchor t) (reverse t) (f t) (L t)
      let F := fun t => (A t).footprint.finsetCells
      let C := fun t => (A t).carrier.finsetCells
      (S : Set ι).PairwiseDisjoint C →
      (∀ t ∈ S, C t ⊆ ambient) →
      (∀ t ∈ S, ∀ j, f t j ≤ L t j ∧ (M : ℕ) ∣ L t j) →
      (∀ t ∈ S, 0 < len t → start < level t → level t < start + (H : ℤ) →
        D ≤ f t 0 ∧ start + (D : ℤ) ≤ level t) →
      let R := physicalBandPrefill S i start H level len C
      FiniteRegionTiling P R ∧ R ⊆ extrudedRegion i start H ambient ∧
        Disjoint R (physicalBandPunctures S i start H level len F) := by
  obtain ⟨D, hD, fill⟩ := hP.exists_openCornerOverlay_threshold_four
  refine ⟨D, hD, ?_⟩
  intro ι S start H level len anchor reverse f L ambient A F C hDisj hA hL hWide R
  let starts := S.filter fun t => 0 < len t ∧ start < level t ∧ level t < start + (H : ℤ)
  have hStart (t : ι) (ht : t ∈ starts) := (Finset.mem_filter.mp ht).2
  have hMember (t : ι) (ht : t ∈ starts) : t ∈ S := (Finset.mem_filter.mp ht).1
  have hFront (t : ι) (ht : t ∈ starts) :
      (((level t - start).toNat : ℕ) : ℤ) = level t - start :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hStart t ht).2.1.le)
  have hTile (t : ι) (ht : t ∈ starts) : FiniteRegionTiling P (literalPrefixRegion i start (level t) (C t)) := by
    obtain ⟨hWidth, hLen⟩ := hWide t (hMember t ht) (hStart t ht).1 (hStart t ht).2.1 (hStart t ht).2.2
    have hD' : D ≤ (level t - start).toNat := by
      apply Int.ofNat_le.mp
      rw [hFront t ht]
      omega
    exact (fill M hM i (anchor t) (reverse t) (f t) (L t) start (level t - start).toNat (len t)
      (fun j => (hL t (hMember t ht) j).1) (fun j => (hL t (hMember t ht) j).2) hWidth (Or.inr hD')).1
  have hOn (t : ι) {u : Site 4} (hu : u ∈ literalPrefixRegion i start (level t) (C t)) :
      i.removeNth u ∈ C t := ((mem_extrudedRegion _ _ _ _ u).mp hu).2.2
  have hInFoot (t : ι) (ht : t ∈ S) : F t ⊆ C t :=
    (openCornerArenas_partitions (anchor t) (reverse t) (f t) (L t) (fun j => (hL t ht j).1)).footprint_inCarrier
  refine ⟨?_, ?_, ?_⟩
  · change FiniteRegionTiling P (starts.biUnion fun t => literalPrefixRegion i start (level t) (C t))
    apply FiniteRegionTiling.biUnion
    · intro t ht s hs he
      apply Finset.disjoint_left.mpr
      intro u hu hv
      exact Finset.disjoint_left.mp (hDisj (hMember t ht) (hMember s hs) he) (hOn t hu) (hOn s hv)
    · exact hTile
  · intro u hu
    obtain ⟨t, ht, hu⟩ := Finset.mem_biUnion.mp hu
    have hh := (mem_extrudedRegion i start (level t - start).toNat (C t) u).mp hu
    rw [hFront t ht] at hh
    exact (mem_extrudedRegion _ _ _ _ u).mpr ⟨hh.1, by have h := (hStart t ht).2.2; omega,
      hA t (hMember t ht) hh.2.2⟩
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨t, ht, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨s, hs, hv⟩ := Finset.mem_biUnion.mp hv
    have hv' := (mem_extrudedRegion _ _ _ _ u).mp (Finset.mem_inter.mp hv).1
    by_cases he : t = s
    · subst s
      have h := (mem_extrudedRegion i start (level t - start).toNat (C t) u).mp hu
      rw [hFront t ht] at h
      omega
    · exact Finset.disjoint_left.mp (hDisj (hMember t ht) hs he) (hOn t hu) (hInFoot s hs hv'.2.2)





end LiteralCohortTags

end ContinuousRectangleTilings

end

/-! A grouped port family keeps every original normal, width, and separation. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

theorem biUnion_protection {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ} {forward : Bool}
    {κ : Type} [Fintype κ] (U : κ → Finset (Site 4))
    (S : ∀ c, LiteralMoviePorts M movie face upper bound forward (U c))
    (hSep : Pairwise fun c d => Disjoint (U c) (U d)) (width guard : ℤ)
    (hWidth : ∀ c t j, j ≠ (S c).normal t → width ≤ ((S c).box t).upper j - ((S c).box t).lower j)
    (hGuard : Pairwise fun p q : Σ c, Fin (S c).count =>
      (projectedLatticeBox ((S p.1).box p.2) movie).SeparatedBy
        (projectedLatticeBox ((S q.1).box q.2) movie) guard) :
    let R := biUnion U S hSep
    (∀ t j, j ≠ R.normal t → width ≤ (R.box t).upper j - (R.box t).lower j) ∧
      Pairwise (fun p q => (projectedLatticeBox (R.box p) movie).SeparatedBy
        (projectedLatticeBox (R.box q) movie) guard) := by
  classical
  intro R
  let ι := Σ c : κ, Fin (S c).count
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hBox (t : Fin R.count) : R.box t = (S (e t).1).box (e t).2 := rfl
  have hNormal (t : Fin R.count) : R.normal t = (S (e t).1).normal (e t).2 := rfl
  refine ⟨?_, ?_⟩
  · intro t j hj
    rw [hNormal] at hj
    rw [hBox]
    exact hWidth (e t).1 (e t).2 j hj
  · intro p q hne
    rw [hBox, hBox]
    exact hGuard (fun h => hne (e.injective h))

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

end

/-! Read source ports at the actual arena that emitted them. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

theorem LiteralCohortStageCertificate.port_origin
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale upper bound height : ℕ} {start cut : ℤ}
    {arena input : Finset (Site 3)} {n : ℕ} {a : Fin n → Atom P}
    (C : LiteralCohortStageCertificate P M movie scale upper bound start cut height arena input a)
    (t : Fin C.streams.count) :
    cut ≤ (C.streams.box t).lower movie ∧
      (C.streams.footprint t).finsetCells ⊆ arena \ arrayRowBase movie scale a := by
  have hIn : (C.streams.box t).finsetCells ⊆ C.ports := by
    intro x hx
    rw [← C.streams.cover]
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hx⟩
  constructor
  · let u := (C.streams.box t).lower
    have hu : u ∈ (C.streams.box t).finsetCells := by
      apply ((C.streams.box t).mem_finsetCells_iff _).mpr
      intro j
      refine ⟨le_rfl, ?_⟩
      by_cases h : j = C.streams.normal t
      · rw [h]
        exact C.streams.normal_pos t
      · exact sub_pos.mp (C.streams.transverse t j h).1
    exact ((mem_extrudedRegion _ _ _ _ u).mp (C.portsContained (hIn hu))).1
  · intro x hx
    let u : Site 4 := movie.insertNth (LiteralMoviePorts.nearMovieLevel (start + (height : ℤ)) true) x
    have hu : u ∈ (C.streams.box t).finsetCells := (C.streams.footprint_mem_iff t x).mp hx
    have h := ((mem_extrudedRegion _ _ _ _ u).mp (C.portsContained (hIn hu))).2.2
    simpa only [u, Fin.removeNth_insertNth] using h

/-- The assembled output box and normal are exactly one local source
box and its own normal; there is no new carrier choice after assembly. -/
theorem ProjectedArray.LiteralMoviePorts.biUnion_exact_source
    {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ} {forward : Bool}
    {κ : Type} [Fintype κ] (U : κ → Finset (Site 4))
    (S : ∀ c, LiteralMoviePorts M movie face upper bound forward (U c))
    (hSep : Pairwise fun c d => Disjoint (U c) (U d)) :
    let R := biUnion U S hSep
    ∀ t, ∃ (c : κ) (p : Fin (S c).count), R.box t = (S c).box p ∧ R.normal t = (S c).normal p := by
  classical
  intro R t
  let I := Σ c : κ, Fin (S c).count
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  exact ⟨(e t).1, (e t).2, rfl, rfl⟩

theorem ProjectedArray.LiteralMoviePorts.footprint_nonempty
    {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ} {forward : Bool}
    {U : Finset (Site 4)} (S : LiteralMoviePorts M movie face upper bound forward U) (t : Fin S.count) :
    (S.footprint t).finsetCells.Nonempty := by
  refine ⟨(S.footprint t).lower, ((S.footprint t).mem_finsetCells_iff _).mpr fun j => ⟨le_rfl, ?_⟩⟩
  change (S.box t).lower (movie.succAbove j) < (S.box t).upper (movie.succAbove j)
  by_cases h : movie.succAbove j = S.normal t
  · rw [h]
    exact S.normal_pos t
  · exact sub_pos.mp (S.transverse t _ h).1

end ContinuousRectangleTilings

end

/-! The physical cohort band with the protected stream widths required by the recoder. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

theorem LiteralCohortStageCertificate.assemble_protectedArrayStage_with_provenance {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {scale upper bound height : ℕ} {start : ℤ} {κ : Type} [Fintype κ]
    (cut : κ → ℤ) (arena input : κ → Finset (Site 3)) (count : κ → ℕ)
    (a : ∀ c, Fin (count c) → Atom P)
    (C : ∀ c, LiteralCohortStageCertificate P M movie scale upper bound start (cut c) height (arena c) (input c) (a c))
    (base parked : Finset (Site 3)) (physical prefill : Finset (Site 4)) (width guard : ℤ)
    (hScale : 0 < scale) (hPark : parked ⊆ base)
    (hIn : ∀ c, arena c ⊆ base \ parked) (hPair : Pairwise fun c d => Disjoint (arena c) (arena d))
    (hRepeat : ∀ R ∈ P, (R movie : ℕ) ∣ height)
    (hExterior : FiniteRegionTiling (deleteAxisPalette P movie) ((base \ parked) \ Finset.univ.biUnion arena))
    (hLedger : physical ∪ prefill = extrudedRegion movie start height parked ∪
      Finset.univ.biUnion (fun c => literalPrefixRegion movie start (cut c) (input c)))
    (hPrefillClear : Disjoint prefill physical) (hPrefill : FiniteRegionTiling P prefill)
    (hWidth : ∀ c t j, j ≠ (C c).streams.normal t →
      width ≤ ((C c).streams.box t).upper j - ((C c).streams.box t).lower j)
    (hGuard : Pairwise fun p q : Σ c, Fin (C c).streams.count =>
      (projectedLatticeBox ((C p.1).streams.box p.2) movie).SeparatedBy
        (projectedLatticeBox ((C q.1).streams.box q.2) movie) guard) :
    let ports := Finset.univ.biUnion fun c => (C c).ports
    ∃ (A : ArrayBoundary P movie scale)
      (S : LiteralMoviePorts M movie (start + (height : ℤ)) upper (Fintype.card κ * bound) true ports),
      (∀ t j, j ≠ S.normal t → width ≤ (S.box t).upper j - (S.box t).lower j) ∧
      (Pairwise fun t u => (projectedLatticeBox (S.box t) movie).SeparatedBy
        (projectedLatticeBox (S.box u) movie) guard) ∧
      (∀ c j, ((a c j).tile, (a c j).anchor) ∈ A.carriers ∧ A.atom ((a c j).tile, (a c j).anchor) = a c j) ∧
      (∀ p ∈ A.carriers, ∃ c j, A.atom p = a c j) ∧
      (∀ t, ∃ (c : κ) (j : Fin (C c).streams.count),
        S.box t = (C c).streams.box j ∧ S.normal t = (C c).streams.normal j ∧
        cut c ≤ (S.box t).lower movie ∧
        (S.footprint t).finsetCells ⊆ arena c \ arrayRowBase movie scale (a c)) ∧
      PositiveArrayStage base (ArrayBoundary.empty P movie scale) A (physical ∪ ports) start height := by
  intro ports
  obtain ⟨A, _, hArray, hReadback, hStage⟩ := LiteralCohortStageCertificate.assemble_arrayStage_with_readback cut arena input count a C
    base parked physical prefill hScale hPark hIn hPair hRepeat hExterior hLedger hPrefillClear hPrefill
  let U (c : κ) := (C c).ports
  let S (c : κ) := (C c).streams
  have hBase (c : κ) {u : Site 4} (hu : u ∈ U c) : movie.removeNth u ∈ arena c :=
    (Finset.mem_sdiff.mp ((mem_extrudedRegion _ _ _ _ u).mp ((C c).portsContained hu)).2.2).1
  have hApart : Pairwise fun c d => Disjoint (U c) (U d) := by
    intro c d hne
    exact Finset.disjoint_left.mpr fun _ hu hv => Finset.disjoint_left.mp (hPair hne) (hBase c hu) (hBase d hv)
  obtain ⟨hW, hG⟩ := LiteralMoviePorts.biUnion_protection U S hApart width guard hWidth hGuard
  let R := LiteralMoviePorts.biUnion U S hApart
  have hSource : ∀ t, ∃ (c : κ) (j : Fin (S c).count),
      R.box t = (S c).box j ∧ R.normal t = (S c).normal j :=
    LiteralMoviePorts.biUnion_exact_source U S hApart
  refine ⟨A, R, hW, hG, hArray, hReadback, ?_, hStage⟩
  intro t
  obtain ⟨c, j, hBox, hNormal⟩ := hSource t
  have h := (C c).port_origin j
  refine ⟨c, j, hBox, hNormal, ?_, ?_⟩
  · rw [hBox]
    exact h.1
  · change (projectedLatticeBox (R.box t) movie).finsetCells ⊆ _
    rw [hBox]
    exact h.2









end ContinuousRectangleTilings

end

/-! Several disjoint native pieces may share one literal event cut. -/
set_option autoImplicit false
set_option maxHeartbeats 3100000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

/-- The exact four-dimensional lower-prefix ledger of a refined
family of cohorts. In particular direct collars can be separate
positive certificates at the same physical G cut. -/
theorem refinedLiteralPrefixes_eq
    {κ V : Type*} [Fintype κ] [Fintype V] [DecidableEq V]
    (movie : Fin 4) (start : ℤ) (cut : V → ℤ) (owner : κ → V)
    (input : V → Finset (Site 3)) (piece : κ → Finset (Site 3))
    (hRead : ∀ v, ((Finset.univ : Finset κ).filter fun p => owner p = v).biUnion piece = input v) :
    (Finset.univ.biUnion fun p => literalPrefixRegion movie start (cut (owner p)) (piece p)) =
      Finset.univ.biUnion fun v => literalPrefixRegion movie start (cut v) (input v) := by
  classical
  have hSplit (v : V) :
      literalPrefixRegion movie start (cut v) (input v) =
        ((Finset.univ : Finset κ).filter fun p => owner p = v).biUnion
          (fun p => literalPrefixRegion movie start (cut v) (piece p)) := by
    rw [← hRead v]
    exact extrudedRegion_biUnion movie start ((cut v - start).toNat) _ _
  ext x
  simp only [hSplit, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨owner p, p, rfl, hp⟩
  · rintro ⟨v, p, h, hp⟩
    exact ⟨p, by simpa only [h] using hp⟩

/-- A refined family has the same literal punctures and carrier
prefill as the unrefined cut inventory, including the parked array
supports that the next run of the movie retains. -/
theorem refinedPhysicalPunctureLedger_withStationary
    {ι : Type} {κ : Type*} [Fintype κ] (S : Finset ι) (movie : Fin 4) (start : ℤ) (height : ℕ)
    (level : ι → ℤ) (len : ι → ℕ) (F carrier : ι → Finset (Site 3))
    (stationary : Finset (Site 3)) (hF : ∀ p ∈ S, F p ⊆ carrier p) :
    let top := start + (height : ℤ)
    let T := Cut S level len start top
    let parked := (parkedBandPorts S start height level len).biUnion F ∪ stationary
    let physical := physicalBandPunctures S movie start height level len F ∪ extrudedRegion movie start height stationary
    let prefill := physicalBandPrefill S movie start height level len carrier
    let input (t : T) := cohortPrefixBase S level len start top F carrier t
    ∀ (owner : κ → T) (piece : κ → Finset (Site 3)),
      (∀ t, ((Finset.univ : Finset κ).filter fun p => owner p = t).biUnion piece = input t) →
      physical ∪ prefill = extrudedRegion movie start height parked ∪
        (Finset.univ.biUnion fun p => literalPrefixRegion movie start (owner p).val (piece p)) := by
  intro top T parked physical prefill input owner piece hRead
  rw [refinedLiteralPrefixes_eq movie start (fun t : T => t.val) owner input piece hRead]
  have hMain := physicalBand_punctures_prefill_eq_cohortPrefixes_parked S movie start height level len F carrier hF
  let fixed := extrudedRegion movie start height stationary
  have hP : extrudedRegion movie start height parked =
      extrudedRegion movie start height ((parkedBandPorts S start height level len).biUnion F) ∪ fixed := by
    ext x
    simp only [parked, fixed, Finset.mem_union, mem_extrudedRegion]
    tauto
  change (physicalBandPunctures S movie start height level len F ∪ fixed) ∪ prefill = _
  calc
    _ = (physicalBandPunctures S movie start height level len F ∪ prefill) ∪ fixed := by ac_rfl
    _ = _ := by
      rw [hP, hMain]
      ac_rfl

end ContinuousRectangleTilings.LiteralCohortTags

end

/-! The literal cut inventory after splitting off each starting collar. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

variable {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)









/-- Every literal physical prefix is covered exactly after separating the
ordinary cohort and all direct starting collars at its assigned height. -/
theorem refined_startingCut_prefix_eq
    (F carrier : ι → Finset (Site 3))
    (C : ↥(startingCollarSlots S level len start top) → StartingColumnCollar)
    (hRead : ∀ t, (C t).original.gTerminal = slotRawInput S level len start top F carrier t.val)
    (hY : ∀ t, (C t).footprintWidth 1 + (C t).collarWidth 0 ≤ (C t).carrierWidth 1)
    (hZ : ∀ t, (C t).footprintWidth 2 + (C t).collarWidth 1 ≤ (C t).carrierWidth 2) :
    let K := Cut S level len start top
    let U := ↥(startingCollarSlots S level len start top)
    let owner : K ⊕ U → K := Sum.elim id (fun t => slotCut S level len start top t.val)
    let piece : K ⊕ U → Finset (Site 3) :=
      Sum.elim (fun z => (groups S level len start top z).biUnion
        (slotTrimmedInput S level len start top F carrier C)) (fun t => (C t).directInput)
    ∀ z, (Finset.univ.filter fun p => owner p = z).biUnion piece =
       cohortPrefixBase S level len start top F carrier z := by
  classical
  intro K U owner piece z
  have owner_iff (t : U) : owner (.inr t) = z ↔ t.val ∈ groups S level len start top z := by
    rw [mem_groups]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hSplit (t : U) : (C t).directInput ∪ (C t).remainingG =
      slotRawInput S level len start top F carrier t.val :=
    ((C t).directInput_union_remainingG (hY t) (hZ t)).trans (hRead t)
  ext x
  change (x ∈ (Finset.univ.filter fun p => owner p = z).biUnion piece) ↔
    x ∈ (groups S level len start top z).biUnion (slotRawInput S level len start top F carrier)
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p | t, hp, hx⟩
    · change p = z at hp
      subst p
      obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp hx
      refine ⟨u, hu, ?_⟩
      by_cases h : u ∈ startingCollarSlots S level len start top
      · simp only [slotTrimmedInput, dif_pos h] at hxu
        rw [← hSplit ⟨u, h⟩]
        exact Finset.mem_union_right _ hxu
      · simpa only [slotTrimmedInput, dif_neg h] using hxu
    · exact ⟨t.val, (owner_iff t).mp hp, hSplit t ▸ Finset.mem_union_left _ hx⟩
  · rintro ⟨t, ht, hx⟩
    by_cases h : t ∈ startingCollarSlots S level len start top
    · let u : U := ⟨t, h⟩
      have hxu : x ∈ (C u).directInput ∪ (C u).remainingG := (hSplit u).symm ▸ hx
      rcases Finset.mem_union.mp hxu with hd | hr
      · exact ⟨.inr u, (owner_iff u).mpr ht, hd⟩
      · exact ⟨.inl z, rfl, Finset.mem_biUnion.mpr ⟨t, ht, by simpa only [slotTrimmedInput, dif_pos h] using hr⟩⟩
    · exact ⟨.inl z, rfl, Finset.mem_biUnion.mpr ⟨t, ht, by simpa only [slotTrimmedInput, dif_neg h] using hx⟩⟩

end ContinuousRectangleTilings.LiteralCohortTags

end

/-! Close a physical event band with independently compiled literal cut pieces. -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray

/-- Ordinary cohorts and each starting-column collar can keep separate
certificates at the same physical cut. Restoring the carrier prefill
gives one literal positive stage with the original physical holes, the
untouched stationary columns and the actual exported array atoms. -/
theorem exists_close_refinedPhysicalEventStage_four_with_provenance {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ {ι κ : Type} [Fintype κ] (S : Finset ι) (start : ℤ) (height : ℕ) (level : ι → ℤ) (len : ι → ℕ)
      (anchor : ι → Site 3) (s : ι → Fin 3 → Bool) (f L : ι → Fin 3 → ℕ)
      (base stationary : Finset (Site 3)) (scale upper bound : ℕ),
      let top := start + (height : ℤ)
      let T := Cut S level len start top
      let A (p : ι) := openCornerArenas (anchor p) (s p) (f p) (L p)
      let F (p : ι) := (A p).footprint.finsetCells
      let carrier (p : ι) := (A p).carrier.finsetCells
      let parked := (parkedBandPorts S start height level len).biUnion F ∪ stationary
      let input (t : T) := cohortPrefixBase S level len start top F carrier t
      let physical := physicalBandPunctures S movie start height level len F ∪ extrudedRegion movie start height stationary
      (S : Set ι).PairwiseDisjoint carrier →
      (∀ p ∈ S, carrier p ⊆ base) →
      stationary ⊆ base → (∀ p ∈ S, Disjoint (carrier p) stationary) →
      (∀ p ∈ S, ∀ j, f p j ≤ L p j ∧ (M : ℕ) ∣ L p j) →
      (∀ p ∈ S, 0 < len p → start < level p → level p < top → minimum ≤ f p 0 ∧ start + (minimum : ℤ) ≤ level p) →
      0 < scale → (M : ℕ) ∣ height →
      ∀ (owner : κ → T) (arena piece : κ → Finset (Site 3)) (size : κ → ℕ) (atoms : ∀ t, Fin (size t) → Atom P)
        (X : ∀ p, LiteralCohortStageCertificate P M movie scale upper bound start (owner p).val height (arena p) (piece p) (atoms p))
        (width guard : ℤ),
      (∀ t, (Finset.univ.filter fun p => owner p = t).biUnion piece = input t) →
      (∀ t, arena t ⊆ base \ parked) → Pairwise (fun t u => Disjoint (arena t) (arena u)) →
      FiniteRegionTiling (deleteAxisPalette P movie) ((base \ parked) \ Finset.univ.biUnion arena) →
      (∀ t p j, j ≠ (X t).streams.normal p →
        width ≤ ((X t).streams.box p).upper j - ((X t).streams.box p).lower j) →
      (Pairwise fun p q : Σ t, Fin (X t).streams.count =>
        ((X p.1).streams.footprint p.2).SeparatedBy ((X q.1).streams.footprint q.2) guard) →
      let ports := Finset.univ.biUnion fun t => (X t).ports
      ∃ (inventory : ArrayBoundary P movie scale)
        (streams : LiteralMoviePorts M movie top upper (Fintype.card κ * bound) true ports),
        (∀ t j, j ≠ streams.normal t → width ≤ (streams.box t).upper j - (streams.box t).lower j) ∧
        (Pairwise fun t u => (streams.footprint t).SeparatedBy (streams.footprint u) guard) ∧
        (∀ t j, ((atoms t j).tile, (atoms t j).anchor) ∈ inventory.carriers ∧
          inventory.atom ((atoms t j).tile, (atoms t j).anchor) = atoms t j) ∧
        (∀ p ∈ inventory.carriers, ∃ t j, inventory.atom p = atoms t j) ∧
        (∀ t, ∃ (c : κ) (j : Fin (X c).streams.count),
          streams.box t = (X c).streams.box j ∧ streams.normal t = (X c).streams.normal j ∧
          (owner c).val ≤ (streams.box t).lower movie ∧
          (streams.footprint t).finsetCells ⊆ arena c \ arrayRowBase movie scale (atoms c)) ∧
        PositiveArrayStage base (ArrayBoundary.empty P movie scale) inventory (physical ∪ ports) start height := by
  classical
  obtain ⟨minimum, hMinimum, fill⟩ := exists_positivePhysicalBandPrefill_four hP M movie hM
  refine ⟨minimum, hMinimum, ?_⟩
  intro ι κ _ S start height level len anchor s f L base stationary scale upper bound top T A F carrier parked input physical
    hDisj hCar hSta hStaSep hL hMargins hScale hHeight owner arena piece size atoms X width guard hRead hSub hPair
    hExterior hWidth hGuard ports
  have hF (p : ι) (hp : p ∈ S) : F p ⊆ carrier p :=
    (openCornerArenas_partitions (anchor p) (s p) (f p) (L p) (fun j => (hL p hp j).1)).footprint_inCarrier
  have hPark : parked ⊆ base := by
    apply Finset.union_subset _ hSta
    intro x hx
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    have hp' := (Finset.mem_filter.mp hp).1
    exact hCar p hp' (hF p hp' hx)
  let prefill := physicalBandPrefill S movie start height level len carrier
  obtain ⟨hTile, _, hClear⟩ := fill S start height level len anchor s f L base hDisj hCar hL hMargins
  have hStation : Disjoint prefill (extrudedRegion movie start height stationary) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.disjoint_left.mp (hStaSep p (Finset.mem_filter.mp hp).1)
      ((mem_extrudedRegion _ _ _ _ x).mp hx).2.2 ((mem_extrudedRegion _ _ _ _ x).mp hy).2.2
  have hLedger := refinedPhysicalPunctureLedger_withStationary S movie start height level len F carrier stationary hF
    owner piece hRead
  exact LiteralCohortStageCertificate.assemble_protectedArrayStage_with_provenance
    (fun p => (owner p).val) arena piece size atoms X base parked physical prefill width guard
    hScale hPark hSub hPair (fun R hR => (hM R hR movie).trans hHeight)
    hExterior hLedger (Finset.disjoint_union_right.mpr ⟨hClear, hStation⟩) hTile hWidth hGuard





end ContinuousRectangleTilings.LiteralCohortTags

end

/-! Literal site exclusion implies a uniform projected separation bound. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.HalfOpenLatticeBox



theorem separatedBy_iff_disjoint_guardNeighborhood {d : ℕ} (B S : HalfOpenLatticeBox d)
    (gap : ℤ) (hg : 0 ≤ gap) (hB : ∀ j, B.lower j < B.upper j) (hS : ∀ j, S.lower j < S.upper j) :
    B.SeparatedBy S gap ↔ Disjoint B.cells (S.guardNeighborhood gap).cells := by
  constructor
  · rintro ⟨j, h | h⟩
    all_goals
      apply Set.disjoint_left.mpr
      intro x hx hy
      have hp := hx j
      have hq := hy j
      change S.lower j - gap ≤ x j ∧ x j < S.upper j + gap at hq
      omega
  · intro h
    have hR (j : Fin d) : (S.guardNeighborhood gap).lower j < (S.guardNeighborhood gap).upper j := by
      change S.lower j - gap < S.upper j + gap
      have hp := hS j
      omega
    obtain ⟨j, hj | hj⟩ := separatedBy_zero_of_cells_disjoint hB hR h
    · refine ⟨j, Or.inl ?_⟩
      change B.upper j + 0 ≤ S.lower j - gap at hj
      omega
    · refine ⟨j, Or.inr ?_⟩
      change S.upper j + gap + 0 ≤ B.lower j at hj
      omega

theorem separatedBy_of_avoids_guardNeighborhood {d : ℕ} (B S : HalfOpenLatticeBox d)
    (arena : Finset (Site d)) (gap : ℤ) (hg : 0 ≤ gap)
    (hB : ∀ j, B.lower j < B.upper j) (hS : ∀ j, S.lower j < S.upper j)
    (hInside : B.finsetCells ⊆ arena)
    (hClear : Disjoint arena (S.guardNeighborhood gap).finsetCells) :
    B.SeparatedBy S gap := by
  apply (separatedBy_iff_disjoint_guardNeighborhood B S gap hg hB hS).mpr
  exact Set.disjoint_left.mpr fun x hx hs => Finset.disjoint_left.mp hClear
    (hInside ((B.mem_finsetCells_iff x).mpr hx)) (((S.guardNeighborhood gap).mem_finsetCells_iff x).mpr hs)

end ContinuousRectangleTilings.HalfOpenLatticeBox

end

/-! The exact starting G cohort with the two direct collar exports attached. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

theorem LiteralCohortStageCertificate.footprint_subset_arena
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale upper bound height : ℕ} {start cut : ℤ}
    {arena input : Finset (Site 3)} {n : ℕ} {a : Fin n → Atom P}
    (C : LiteralCohortStageCertificate P M movie scale upper bound start cut height arena input a)
    (t : Fin C.streams.count) : (C.streams.footprint t).finsetCells ⊆ arena := by
  intro x hx
  let u : Site 4 := movie.insertNth (LiteralMoviePorts.nearMovieLevel (start + (height : ℤ)) true) x
  have hBox := (C.streams.footprint_mem_iff t x).mp hx
  have hu : u ∈ C.ports := by
    rw [← C.streams.cover]
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hBox⟩
  have ht := (mem_extrudedRegion _ _ _ _ u).mp (C.portsContained hu)
  have hv := (Finset.mem_sdiff.mp ht.2.2).1
  simpa only [u, Fin.removeNth_insertNth] using hv

theorem ProjectedArray.LiteralMoviePorts.footprint_pos
    {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ} {forward : Bool} {U : Finset (Site 4)}
    (S : LiteralMoviePorts M movie face upper bound forward U) (t : Fin S.count) (j : Fin 3) :
    (S.footprint t).lower j < (S.footprint t).upper j := by
  change (S.box t).lower (movie.succAbove j) < (S.box t).upper (movie.succAbove j)
  by_cases h : movie.succAbove j = S.normal t
  · rw [h]
    exact S.normal_pos t
  · exact sub_pos.mp (S.transverse t _ h).1



end ContinuousRectangleTilings

end

/-! Every emitted port starts after its own physical prefix has ended. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralCohortStageCertificate

theorem ports_disjoint_physical_of_prefixLedger {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {scale upper bound height : ℕ} {start : ℤ} {κ : Type} [Fintype κ]
    {cut : κ → ℤ} {arena input : κ → Finset (Site 3)} {count : κ → ℕ}
    {a : ∀ c, Fin (count c) → Atom P}
    (C : ∀ c, LiteralCohortStageCertificate P M movie scale upper bound start (cut c) height (arena c) (input c) (a c))
    {base parked : Finset (Site 3)} {physical prefill : Finset (Site 4)}
    (hIn : ∀ c, arena c ⊆ base \ parked)
    (hPair : Pairwise fun c d => Disjoint (arena c) (arena d))
    (hLedger : physical ∪ prefill = extrudedRegion movie start height parked ∪
      Finset.univ.biUnion (fun c => literalPrefixRegion movie start (cut c) (input c))) :
    Disjoint (Finset.univ.biUnion fun c => (C c).ports) physical := by
  apply Finset.disjoint_left.mpr
  intro u hu hPhysical
  obtain ⟨c, _, hPort⟩ := Finset.mem_biUnion.mp hu
  have hTail := (mem_extrudedRegion _ _ _ _ u).mp ((C c).portsContained hPort)
  have hPortBase := (Finset.mem_sdiff.mp hTail.2.2).1
  have hSource : u ∈ extrudedRegion movie start height parked ∪
      Finset.univ.biUnion (fun c => literalPrefixRegion movie start (cut c) (input c)) := by
    rw [← hLedger]
    exact Finset.mem_union_left _ hPhysical
  rcases Finset.mem_union.mp hSource with hPark | hPrefixes
  · exact (Finset.mem_sdiff.mp (hIn c hPortBase)).2 ((mem_extrudedRegion _ _ _ _ u).mp hPark).2.2
  · obtain ⟨d, _, hd⟩ := Finset.mem_biUnion.mp hPrefixes
    have hPrefix := (mem_extrudedRegion _ _ _ _ u).mp hd
    by_cases h : c = d
    · subst d
      have hLength : ((cut c - start).toNat : ℤ) = cut c - start :=
        Int.toNat_of_nonneg (sub_nonneg.mpr (C c).cutFits.1)
      have hlo := hTail.1
      have hhi := hPrefix.2.1
      omega
    · exact Finset.disjoint_left.mp (hPair h) hPortBase ((C d).inputFits hPrefix.2.2)

end ContinuousRectangleTilings.ProjectedArray.LiteralCohortStageCertificate

end

/-! Keep the late room needed by a collector independent of early wall contact. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem HalfOpenLatticeBox.normalFarMargin_of_width {d : ℕ}
    {A R : HalfOpenLatticeBox d} (j : Fin d) (far : ℤ)
    (hWidth : R.upper j - R.lower j + 2 * far ≤ A.upper j - A.lower j) :
    far ≤ R.lower j - A.lower j ∨ far ≤ A.upper j - R.upper j := by
  omega







namespace EventStreamFarMargin

theorem of_normal_readback {B R : HalfOpenLatticeBox 3} {movie normal : Fin 4}
    {Q : HalfOpenLatticeBox 4} {j : Fin 3} {far : ℕ}
    (hn : movie.succAbove j = normal)
    (hl : R.lower j ≤ Q.lower normal) (hu : Q.upper normal ≤ R.upper j)
    (h : (far : ℤ) ≤ R.lower j - B.lower j ∨ (far : ℤ) ≤ B.upper j - R.upper j) :
    EventStreamFarMargin B movie Q normal far := by
  intro i hi
  have e : i = j := Fin.succAbove_right_injective (hi.trans hn.symm)
  subst i
  exact h.imp (fun hL => by omega) (fun hU => by omega)





end EventStreamFarMargin

namespace StartingColumnCollar

theorem source_farMargin_of_faceWidth (C : StartingColumnCollar) (B : HalfOpenLatticeBox 3)
    (movie : Fin 4) (Q : HalfOpenLatticeBox 4) (axis : Fin 4) (k : Fin 2) (far : ℕ)
    (hAxis : axis = movie.succAbove (normal k))
    (hL : Q.lower axis = (C.face k).lower (normal k))
    (hU : Q.upper axis = (C.face k).upper (normal k))
    (hRoom : (C.collarWidth k : ℤ) + 2 * (far : ℤ) ≤ B.upper (normal k) - B.lower (normal k)) :
    EventStreamFarMargin B movie Q axis far := by
  apply EventStreamFarMargin.of_normal_readback hAxis.symm hL.ge hU.le
  apply HalfOpenLatticeBox.normalFarMargin_of_width
  simpa only [C.face_normal_width] using hRoom

end StartingColumnCollar

end ContinuousRectangleTilings

end

/-! Complete a literal physical event with every actual source stream protected at the walls. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 15000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray

/-- Compile the ordinary positive cuts and all selected direct collars,
then assemble them on the exact original physical inventory. The projected
exterior and periodic/auxiliary covers are separate genuine positive
inputs. No positive four-dimensional cut certificate is supplied. -/
theorem exists_shoulderedWallRefinedEventCompiler_four_p2mProof_97db2e68fea6 {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (width : ℕ) (hWidth : 0 < width)
    (retile : PrimitiveWindowRetiler P M width) (guard : ℤ) (hg : 0 ≤ guard) :
    ∃ minimum lower upper ordinaryTime ordinaryTransverse aperture : ℕ, ∃ (radius : ℤ) (need : ℕ → Fin 3 → ℕ),
      0 < minimum ∧ 0 < lower ∧ 0 < upper ∧ 0 < ordinaryTime ∧ 0 < ordinaryTransverse ∧ 0 < aperture ∧
      0 < radius ∧ 2 * radius + (M : ℤ) + 1 ≤ (ordinaryTransverse : ℤ) ∧
      (∀ clear j, aperture ≤ need clear j) ∧
      (∀ clear (j : Fin 3), j ≠ 0 → need clear j = aperture) ∧
      ∀ {ι : Type} (S : Finset ι) (B : HalfOpenLatticeBox 3) (start : ℤ) (height : ℕ)
        (level : ι → ℤ) (len : ι → ℕ) (anchor : ι → Site 3) (side : ι → Fin 3 → Bool)
        (f L : ι → Fin 3 → ℕ) (stationary : Finset (Site 3)) (scale bound clear collarMargin buffer arraySpace : ℕ),
      let top := start + (height : ℤ)
      let T := Cut S level len start top
      let D := ↥(startingCollarSlots S level len start top)
      let A (p : ι) := openCornerArenas (anchor p) (side p) (f p) (L p)
      let F (p : ι) := (A p).footprint.finsetCells
      let carrier (p : ι) := (A p).carrier.finsetCells
      let parked := (parkedBandPorts S start height level len).biUnion F ∪ stationary
      let physical := physicalBandPunctures S movie start height level len F ∪
        extrudedRegion movie start height stationary
      (S : Set ι).PairwiseDisjoint carrier →
      (∀ p ∈ S, carrier p ⊆ B.finsetCells) → stationary ⊆ B.finsetCells →
      (∀ p ∈ S, Disjoint (carrier p) stationary) →
      (∀ p ∈ S, ∀ j, f p j ≤ L p j ∧ (M : ℕ) ∣ L p j) →
      (∀ p ∈ S, 0 < len p → start < level p → level p < top →
        minimum ≤ f p 0 ∧ start + (minimum : ℤ) ≤ level p) →
      0 < scale → (M : ℕ) ∣ height → (guard : ℤ) ≤ clear →
      ∀ (C : D → StartingColumnCollar) (core : T → Finset (Site 3)) (count : T → ℕ)
        (atoms : ∀ t, Fin (count t) → Atom P),
      let input (z : T) := (groups S level len start top z).biUnion
        (slotTrimmedInput S level len start top F carrier C)
      let arena (z : T) := input z ∪ core z
      let direct (t : D) := (C t).directBase
      let arrays (z : T) := arrayRowBase movie scale (atoms z)
      (∀ t, (C t).original.gTerminal = slotRawInput S level len start top F carrier t.val) →
      (∀ t, (C t).original.carrier.IsNestedIn B ∧ (C t).extensionWidth 0 = (C t).extensionWidth 1) →
      (∀ t j, max aperture collarMargin ≤ (C t).footprintWidth j) →
      (∀ t j, let w := (![ (C t).extensionWidth 0, (C t).collarWidth 0, (C t).collarWidth 1] : Fin 3 → ℕ) j
        need clear j ≤ w ∧ (M : ℕ) ∣ w ∧ (C t).footprintWidth j + w + collarMargin ≤ (C t).carrierWidth j) →
      (∀ z : T, start + (lower : ℤ) ≤ z.val ∧ z.val + (upper : ℤ) ≤ top) →
      (∀ z : T, Disjoint (input z) (core z)) →
      (∀ z : T, arrays z ⊆ arena z) →
      (∀ z j, (atoms z j).height = (z.val - start).toNat) →
      (∀ z, Pairwise fun j k => Disjoint (arrayFootprint movie (atoms z j) scale).finsetCells
        (arrayFootprint movie (atoms z k) scale).finsetCells) →
      (∀ z, CohortCoreCover M minimum (core z)) →
      ∀ (H : ∀ z, ShoulderedUpperPrimitives P M movie B z.val (top - z.val).toNat buffer
        (2 * bound) radius arraySpace (arena z) (fun p => arrayFootprint movie (atoms z p) scale)),
      (∀ z p, let j := (H z).normal p
        ((max buffer arraySpace : ℕ) : ℤ) ≤ ((H z).box p).lower j - B.lower j ∨
        ((max buffer arraySpace : ℕ) : ℤ) ≤ B.upper j - ((H z).box p).upper j) →
      (∀ d k, ((C d).collarWidth k : ℤ) + 2 * ((max buffer arraySpace : ℕ) : ℤ) ≤
        B.upper (StartingColumnCollar.normal k) - B.lower (StartingColumnCollar.normal k)) →
      buffer ≤ collarMargin →
      (∀ x : T ⊕ D, (Sum.elim arena direct x) ⊆ B.finsetCells \ parked) →
      Pairwise (fun x y : T ⊕ D => Disjoint (Sum.elim arena direct x) (Sum.elim arena direct y)) →
      FiniteRegionTiling (deleteAxisPalette P movie) ((B.finsetCells \ parked) \
        Finset.univ.biUnion (Sum.elim arena direct)) →
      (∀ t (Q : HalfOpenLatticeBox 3), Q.finsetCells ⊆ direct t →
        (∀ j, Q.lower j < Q.upper j) →
        (if (C t).reflected 0 then Q.upper 0 + (clear : ℤ) ≤ (C t).original.footprint.lower 0
         else (C t).original.footprint.upper 0 + (clear : ℤ) ≤ Q.lower 0) →
        (∀ z, Disjoint (arena z) (Q.guardNeighborhood guard).finsetCells) ∧
        (∀ d ≠ t, Disjoint (direct d) (Q.guardNeighborhood guard).finsetCells)) →
      ∃ ports : Finset (Site 4), ∃ inventory : ArrayBoundary P movie scale,
        ∃ streams : LiteralMoviePorts M movie top (width + M) (Fintype.card (T ⊕ D) * max (2 * bound) 2) true ports,
        (∀ t j, j ≠ streams.normal t → (width : ℤ) ≤ (streams.box t).upper j - (streams.box t).lower j) ∧
        (Pairwise fun t u => (streams.footprint t).SeparatedBy (streams.footprint u) guard) ∧
        (∀ z j, ((atoms z j).tile, (atoms z j).anchor) ∈ inventory.carriers ∧
          inventory.atom ((atoms z j).tile, (atoms z j).anchor) = atoms z j) ∧
        (∀ p ∈ inventory.carriers, ∃ z j, inventory.atom p = atoms z j) ∧
        (∀ t, ∃! c : T ⊕ D,
          (Sum.elim Subtype.val (fun u => (slotCut S level len start top u.val).val) c) ≤ (streams.box t).lower movie ∧
          (streams.footprint t).finsetCells ⊆ Sum.elim (fun z => arena z \ arrays z) direct c) ∧
        (∀ t, EventStreamProtectionWithFar B movie (streams.box t) (streams.normal t) buffer arraySpace guard) ∧
        (∀ t,
          (∃ z p, let j := (H z).normal p
            streams.normal t = movie.succAbove j ∧
            ((H z).box p).lower j ≤ (streams.box t).lower (movie.succAbove j) ∧
            (streams.box t).upper (movie.succAbove j) ≤ ((H z).box p).upper j ∧
            (streams.box t).lower (movie.succAbove j) ≡ ((H z).box p).lower j [ZMOD (M : ℤ)] ∧
            (streams.footprint t).finsetCells ⊆ arena z \ arrays z ∧
            (∀ q, (streams.footprint t).SeparatedBy (arrayFootprint movie (atoms z q) scale) (arraySpace : ℤ))) ∨
          (∃ (d : D) (k : Fin 2), let j := StartingColumnCollar.normal k
            streams.normal t = movie.succAbove j ∧
            (streams.box t).lower (movie.succAbove j) = ((C d).face k).lower j ∧
            (streams.box t).upper (movie.succAbove j) = ((C d).face k).upper j ∧
            (streams.footprint t).finsetCells ⊆ (C d).directBase ∧
            (streams.footprint t).SeparatedBy (C d).original.footprint (clear : ℤ))) ∧
        Disjoint ports physical ∧
        PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) inventory (physical ∪ ports) start height := by
  classical
  obtain ⟨lo, radius, hLo, hRadius, buildOrdinary⟩ :=
    hP.exists_shoulderedLiteralCohortCompiler_four M hM movie width hWidth retile guard hg
  let ordinaryTransverse := (2 * radius + (M : ℤ) + 1).toNat
  have hFloor : (0 : ℤ) < 2 * radius + (M : ℤ) + 1 := by positivity
  have hTransWidth : 2 * radius + (M : ℤ) + 1 ≤ (ordinaryTransverse : ℤ) :=
    (Int.toNat_of_nonneg hFloor.le).ge
  have hTransverse : 0 < ordinaryTransverse := Int.ofNat_lt.mp (hFloor.trans_le hTransWidth)
  let uo := 2 * width + (M : ℕ)
  have hUo : 0 < uo := by dsimp [uo]; omega
  obtain ⟨ld, ud, aperture, need, hLd, hUd, hAp, hNeed, hNeedEq, buildDirect⟩ :=
    StartingColumnCollar.exists_wallDirectStartingStage_from_selectedWidths_four hP M hM width hWidth retile guard hg
  obtain ⟨prefill, hPrefill, close⟩ := exists_close_refinedPhysicalEventStage_four_with_provenance hP M movie hM
  let minimum := max lo prefill
  let lower := max minimum ld
  let upper := max uo ud
  have hLM : lo ≤ minimum := le_max_left _ _
  have hPM : prefill ≤ minimum := le_max_right _ _
  have hLL : minimum ≤ lower := le_max_left _ _
  have hDL : ld ≤ lower := le_max_right _ _
  have hOU : uo ≤ upper := le_max_left _ _
  have hDU : ud ≤ upper := le_max_right _ _
  refine ⟨minimum, lower, upper, uo, ordinaryTransverse, aperture, radius, need, hLo.trans_le hLM, hLd.trans_le hDL,
    hUo.trans_le hOU, hUo, hTransverse, hAp, hRadius, hTransWidth, hNeed, hNeedEq, ?_⟩
  intro ι S B start height level len anchor side f L stationary scale bound clear collarMargin buffer arraySpace top T D A F carrier parked physical
    hCarrier hCarrierFit hStat hStatClear hPer hMargins hScale hHeight hClear C core count atoms input arena direct arrays
    hRead hDirectFit hFoot hSizes hCut hApart hArrays hHeights hArrayDisj hCore H hPrimFar hDirectFar hBuM hInside hPair hExterior hGuardGeom
  let owner : T ⊕ D → T := Sum.elim id (fun t => slotCut S level len start top t.val)
  have ho (z : T) : start + (lo : ℤ) ≤ z.val ∧ z.val + (uo : ℤ) ≤ top := by
    have hh := hCut z
    have hx := Int.ofNat_le.mpr (hLM.trans hLL)
    have hy := Int.ofNat_le.mpr hOU
    exact ⟨by omega, by omega⟩
  obtain ⟨O, hOWidth, hOProtect, hOGuard, hOClear, source, hSource⟩ :=
    buildOrdinary B buffer start height scale (2 * bound) arraySpace Subtype.val input core count atoms ho
      (fun z v h => hPair (fun e => h (Sum.inl.inj e))) hApart hArrays hHeights hArrayDisj
      (fun z => (hCore z).weakenWidth hLM) H
  have hd (t : D) : start + (ld : ℤ) ≤ (owner (.inr t)).val ∧ (owner (.inr t)).val + (ud : ℤ) ≤ top := by
    have hh := hCut (owner (.inr t))
    have hx := Int.ofNat_le.mpr hDL
    have hy := Int.ofNat_le.mpr hDU
    exact ⟨by omega, by omega⟩
  choose E hCountD hDWidth hDEnds hOwn hDGuard hCharge hX hDProtect using fun t : D =>
    buildDirect (C t).anchor (C t).reflected (C t).footprintWidth (C t).carrierWidth (C t).collarWidth
      (C t).extensionWidth B clear collarMargin buffer movie start (owner (.inr t)).val height scale
      (hDirectFit t).1 ((hInside (.inr t)).trans Finset.sdiff_subset) hBuM (hDirectFit t).2 (hFoot t) (hSizes t) (hd t).1 (hd t).2
  let piece : T ⊕ D → Finset (Site 3) := Sum.elim input (fun t => (C t).directInput)
  let size : T ⊕ D → ℕ := Sum.elim count (fun _ => 0)
  let array : ∀ p, Fin (size p) → Atom P := fun p => p.casesOn atoms (fun _ => Fin.elim0)
  let X : ∀ p, LiteralCohortStageCertificate P M movie scale (width + M) (max (2 * bound) 2) start (owner p).val height
      (Sum.elim arena direct p) (piece p) (array p) := fun p =>
    p.casesOn (fun z => (O z).widenLimits le_rfl (le_max_left _ _))
      (fun t => (E t).widenLimits le_rfl (le_max_right _ _))
  have hY (t : D) : (C t).footprintWidth 1 + (C t).collarWidth 0 ≤ (C t).carrierWidth 1 := by
    have h := (hSizes t 1).2.2
    change (C t).footprintWidth 1 + (C t).collarWidth 0 + collarMargin ≤ (C t).carrierWidth 1 at h
    omega
  have hZ (t : D) : (C t).footprintWidth 2 + (C t).collarWidth 1 ≤ (C t).carrierWidth 2 := by
    have h := (hSizes t 2).2.2
    change (C t).footprintWidth 2 + (C t).collarWidth 1 + collarMargin ≤ (C t).carrierWidth 2 at h
    omega
  have hPieces := refined_startingCut_prefix_eq S level len start top F carrier C hRead hY hZ
  have hW : ∀ p t j, j ≠ (X p).streams.normal t →
      (width : ℤ) ≤ ((X p).streams.box t).upper j - ((X p).streams.box t).lower j := by
    rintro (z | d) t j hj
    · exact hOWidth z t j hj
    · exact hDWidth d t j hj
  have hHalo (d : D) (t : Fin (E d).streams.count) :=
    hGuardGeom d ((E d).streams.footprint t) ((E d).footprint_subset_arena t)
      ((E d).streams.footprint_pos t) (hX d t)
  have hCross {p : T ⊕ D} (d : D) (i : Fin (X p).streams.count) (j : Fin (E d).streams.count)
      (hp : p ≠ .inr d) : ((X p).streams.footprint i).SeparatedBy ((E d).streams.footprint j) guard := by
    apply HalfOpenLatticeBox.separatedBy_of_avoids_guardNeighborhood _ _ (Sum.elim arena direct p) guard hg
      ((X p).streams.footprint_pos i) ((E d).streams.footprint_pos j) ((X p).footprint_subset_arena i)
    cases p with
    | inl z => exact (hHalo d j).1 z
    | inr t => exact (hHalo d j).2 t (fun e => hp (congrArg Sum.inr e))
  have hProtection : Pairwise fun p q : Σ t, Fin (X t).streams.count =>
      ((X p.1).streams.footprint p.2).SeparatedBy ((X q.1).streams.footprint q.2) guard := by
    rintro ⟨p | p, i⟩ ⟨q | q, j⟩ hn
    · exact hOGuard (show (⟨p, i⟩ : Σ z : T, Fin (O z).streams.count) ≠ ⟨q, j⟩ from
        fun h => hn (congrArg (fun t : Σ z : T, Fin (O z).streams.count =>
          (⟨Sum.inl t.1, t.2⟩ : Σ v : T ⊕ D, Fin (X v).streams.count)) h))
    · exact hCross q i j (Sum.inl_ne_inr)
    · exact HalfOpenLatticeBox.SeparatedBy.symm (hCross (p := .inl q) p j i Sum.inl_ne_inr)
    · by_cases h : p = q
      · subst q
        exact hDGuard p (fun he => hn (by cases he; rfl))
      · exact hCross q i j (fun e => h (Sum.inr.inj e))
  have hFootCarrier (p : ι) (hp : p ∈ S) : F p ⊆ carrier p :=
    (openCornerArenas_partitions (anchor p) (side p) (f p) (L p) (fun j => (hPer p hp j).1)).footprint_inCarrier
  have hLedger := refinedPhysicalPunctureLedger_withStationary S movie start height level len F carrier stationary
    hFootCarrier owner piece hPieces
  have hClearPhysical := LiteralCohortStageCertificate.ports_disjoint_physical_of_prefixLedger X hInside hPair hLedger
  obtain ⟨inventory, streams, hW', hG', hReadArray, hEvery, hOrigin, hPositive⟩ := close S start height level len anchor side f L B.finsetCells
    stationary scale (width + M) (max (2 * bound) 2) hCarrier hCarrierFit hStat hStatClear hPer
    (fun p hp hlen hl ht => by
      have h := hMargins p hp hlen hl ht
      have hh := Int.ofNat_le.mpr hPM
      exact ⟨hPM.trans h.1, by omega⟩)
    hScale hHeight owner (Sum.elim arena direct) piece size array X width guard hPieces hInside hPair hExterior hW hProtection
  refine ⟨_, inventory, streams, hW', hG', (fun z j => hReadArray (.inl z) j), ?_, ?_, ?_, ?_, hClearPhysical, hPositive⟩
  · intro p hp
    obtain ⟨z | d, j, he⟩ := hEvery p hp
    · exact ⟨z, j, he⟩
    · exact Fin.elim0 j
  · intro t
    obtain ⟨p, _, _, _, hCutPort, hScope⟩ := hOrigin t
    let scope : T ⊕ D → Finset (Site 3) := Sum.elim (fun z => arena z \ arrays z) direct
    have hSub (c : T ⊕ D) : scope c ⊆ Sum.elim arena direct c := by
      cases c
      · exact Finset.sdiff_subset
      · exact Finset.Subset.rfl
    have hFit : (streams.footprint t).finsetCells ⊆ scope p := by
      cases p
      · exact hScope
      · exact hScope.trans Finset.sdiff_subset
    have hTime : Sum.elim Subtype.val (fun u => (slotCut S level len start top u.val).val) p ≤
        (streams.box t).lower movie := by
      cases p <;> exact hCutPort
    refine ⟨p, ⟨hTime, hFit⟩, ?_⟩
    intro q hq
    by_contra hn
    obtain ⟨x, hx⟩ := streams.footprint_nonempty t
    exact Finset.disjoint_left.mp (hPair hn) ((hSub q) (hq.2 hx)) ((hSub p) (hFit hx))
  · intro t
    obtain ⟨p | p, j, hBox, hNormal, _, _⟩ := hOrigin t
    · rw [hBox, hNormal]
      refine ⟨hOProtect p j, ?_⟩
      obtain ⟨hn, hl, hu⟩ := hSource p j
      exact EventStreamFarMargin.of_normal_readback hn.symm
        (hn ▸ hl.ge) (hn ▸ hu.le) (hPrimFar p (source p j))
    · rw [hBox, hNormal]
      refine ⟨hDProtect p j, ?_⟩
      obtain ⟨k, hn, hl, hu, _, _⟩ := hDEnds p j
      exact (C p).source_farMargin_of_faceWidth B movie _ _ k _ hn hl hu (hDirectFar p k)
  · intro t
    obtain ⟨p | p, j, hBox, hNormal, _, hScope⟩ := hOrigin t
    · have h := hSource p j
      left
      refine ⟨p, source p j, ?_⟩
      rw [hBox, hNormal]
      have hFootprint : streams.footprint t = (O p).streams.footprint j :=
        congrArg (fun Q => projectedLatticeBox Q movie) hBox
      exact ⟨h.1, h.2.1.ge, h.2.2.le, h.2.1 ▸ Int.ModEq.refl _, hScope,
        hFootprint.symm ▸ hOClear p j⟩
    · obtain ⟨k, hn, hl, hu, _, _⟩ := hDEnds p j
      right
      refine ⟨p, k, ?_⟩
      have hBox' : streams.box t = (E p).streams.box j := hBox
      have hNormal' : streams.normal t = (E p).streams.normal j := hNormal
      rw [hBox', hNormal']
      dsimp only
      have hFootprint : streams.footprint t = (E p).streams.footprint j :=
        congrArg (fun Q => projectedLatticeBox Q movie) hBox'
      exact ⟨hn, hn ▸ hl, hn ▸ hu, hFootprint.symm ▸ (E p).footprint_subset_arena j,
        hFootprint.symm ▸ hOwn p j⟩

end ContinuousRectangleTilings.LiteralCohortTags

end

theorem solution : type_of% @ContinuousRectangleTilings.LiteralCohortTags.exists_shoulderedWallRefinedEventCompiler_four_p2mProof_97db2e68fea6 := @ContinuousRectangleTilings.LiteralCohortTags.exists_shoulderedWallRefinedEventCompiler_four_p2mProof_97db2e68fea6
