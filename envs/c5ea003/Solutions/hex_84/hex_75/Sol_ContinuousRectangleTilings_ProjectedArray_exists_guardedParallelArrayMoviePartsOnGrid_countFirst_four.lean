-- Prove2me | solution 1 for ContinuousRectangleTilings.ProjectedArray.exists_guardedParallelArrayMoviePartsOnGrid_countFirst_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:18:39.579053+00:00
-- url     : https://prove2.me/submissions/df6bfbd2-2af7-4fa1-bb83-3ed71c5fd90a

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
import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_9d.hex_e2.Def_RectangleTilingsSpatialArrayStages
import Definitions.hex_e8.hex_a0.Def_RectangleTilingsArrayGridPlacement
import Definitions.hex_de.hex_42.Def_RectangleTilingsArrayInventory
import Definitions.hex_a5.hex_35.Def_RectangleTilingsParallelArrayTracks
import Definitions.hex_62.hex_22.Def_RectangleTilingsSelectedArrayUpdates
import Definitions.hex_76.hex_0d.Def_RectangleTilingsThreeStageArrayMovie
import Definitions.hex_8f.hex_79.Def_RectangleTilingsWaitingArrayRooms
import Definitions.hex_5c.hex_bb.Def_RectangleTilingsArraySaturation
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_45.hex_43.Def_RectangleTilingsScheduledMovieRestore
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_b4.hex_7b.Def_RectangleTilingsLiteralArrayTracks
import Definitions.hex_34.hex_be.Def_RectangleTilingsArrayStripTiming
import Definitions.hex_43.hex_cf.Def_RectangleTilingsArrayTimeReversal
import Definitions.hex_de.hex_cd.Def_RectangleTilingsParallelArrayMovieParts
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_cb.hex_da.Def_RectangleTilingsBoundedMacroHoleFiller
import Definitions.hex_bb.hex_12.Def_RectangleTilingsRoutedFragmentHoles
import Definitions.hex_4e.hex_43.Def_RectangleTilingsCohortUpperChart
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_31.hex_5e.Def_RectangleTilingsCohortCompressedCapGeometry
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_30.hex_e5.Def_RectangleTilingsOuterCapEndpointArrays
import Definitions.hex_ea.hex_51.Def_RectangleTilingsProtectedFinalArrayCapStage
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_73.hex_32.Def_RectangleTilingsChartAuxiliaryCover
import Definitions.hex_79.hex_af.Def_RectangleTilingsMixedCapCollars
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_ba.hex_fd.Def_RectangleTilingsLocalCohortOutlet
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_58.hex_5a.Def_RectangleTilingsCapDirectShell
import Definitions.hex_fb.hex_02.Def_RectangleTilingsActualCapLookaheadGeometry
import Definitions.hex_2d.hex_49.Def_RectangleTilingsCapLookaheadExtent
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_85.hex_cb.Def_RectangleTilingsGroupedArrayConverters
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_50.hex_d0.Def_RectangleTilingsFlexibleCapCollarPrimitives
import Definitions.hex_9e.hex_a9.Def_RectangleTilingsCohortStretchCover
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_72.hex_15.Def_RectangleTilingsDiagonalFootprintPlacement
import Definitions.hex_53.hex_2f.Def_RectangleTilingsCapRoomStretch
import Definitions.hex_6b.hex_e5.Def_RectangleTilingsCapRoomTemplate
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_9f.hex_f9.Def_RectangleTilingsPhysicalCohortConverter
import Definitions.hex_87.hex_01.Def_RectangleTilingsCountedTrackShoulders
import Definitions.hex_26.hex_0b.Def_RectangleTilingsGuardedArrayStripCore
import Definitions.hex_a1.hex_2d.Def_RectangleTilingsOutsideArrayEndpoints
import Definitions.hex_44.hex_de.Def_RectangleTilingsPhysicalArrayUpdates
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_6b.hex_05.Def_RectangleTilingsParallelArrayPlan
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_54.hex_d6.Def_RectangleTilingsFaceChargeGenerators
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_f0.hex_52.Def_RectangleTilingsParallelArrayUpdates
import Definitions.hex_1b.hex_38.Def_RectangleTilingsPositiveInventory
import Definitions.hex_df.hex_99.Def_RectangleTilingsBoundaryReflection
import Theorems.hex_5f.hex_45.Thm_ContinuousRectangleTilings_ProjectedArray_TwoAxisCondition_exists_periodicRoom_arrayUpdates_four
import Theorems.hex_42.hex_37.Thm_ContinuousRectangleTilings_ProjectedArray_exists_guardedArrayGridStrips_countFirst_four
import Theorems.hex_48.hex_ba.Thm_ContinuousRectangleTilings_ProjectedArray_ArrayBoundary_exists_of_placed

/-!
# Positive sequences of original array updates

Use the tile-spaced phase row to reverse each individual height update.
A zero polynomial inventory is neutral separately at every positive
height, as seen by consecutive coefficient differences.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}





















private theorem coeff_geometricFactor_X {A : Type*} [CommRing A] (n k : ℕ) :
    (geometricFactor (Polynomial.X : Polynomial A) n).coeff k = if k < n then 1 else 0 := by
  unfold geometricFactor
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range]

theorem atomCharge_coeff (M : ℕ+) (i : Fin 4) (a : Atom P) (k : ℕ) :
    (atomCharge M i a).coeff k = if k < a.height then footprintCharge M i a else 0 := by
  unfold atomCharge
  rw [Polynomial.coeff_C_mul, coeff_geometricFactor_X]
  by_cases hk : k < a.height <;> simp [hk]



/-- The footprint charge at one literal positive height is recovered by
taking two consecutive coefficients of the inventory polynomial. -/
theorem inventoryCharge_heightRow (M : ℕ+) (i : Fin 4) (s : Multiset (Atom P)) (k : ℕ) :
    ((s.filter (fun a => a.height = k + 1)).map (footprintCharge M i)).sum =
      (inventoryCharge M i s).coeff k - (inventoryCharge M i s).coeff (k + 1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hone :
        (if a.height = k + 1 then footprintCharge M i a else 0) =
        (atomCharge M i a).coeff k - (atomCharge M i a).coeff (k + 1) := by
      rw [atomCharge_coeff, atomCharge_coeff]
      by_cases ha : a.height = k + 1
      · simp [ha]
      · by_cases hk : k + 1 < a.height
        · simp [ha, hk, (Nat.lt_succ_self k).trans hk]
        · have hk' : ¬ k < a.height := by omega
          simp [ha, hk, hk']
    have hcons (j : ℕ) :
        (inventoryCharge M i (a ::ₘ s)).coeff j =
          (atomCharge M i a).coeff j + (inventoryCharge M i s).coeff j := by
      rw [← Multiset.singleton_add, map_add, Polynomial.coeff_add]
      simp only [inventoryCharge, multisetInventoryCharge_singleton]
    rw [hcons, hcons]
    by_cases ha : a.height = k + 1
    · rw [Multiset.filter_cons_of_pos s ha, Multiset.map_cons, Multiset.sum_cons, ih]
      rw [if_pos ha] at hone
      rw [hone]
      abel
    · rw [Multiset.filter_cons_of_neg s ha, ih]
      simp only [if_neg ha] at hone
      rw [sub_eq_zero.mp hone.symm]
      abel

theorem neutral_inventory_heightRow (M : ℕ+) (i : Fin 4) (s : Multiset (Atom P))
    (hs : inventoryCharge M i s = 0) (k : ℕ) :
    ((s.filter (fun a => a.height = k + 1)).map (footprintCharge M i)).sum = 0 := by
  rw [inventoryCharge_heightRow, hs]
  simp

end ContinuousRectangleTilings.ProjectedArray

end

/-!
# Saturation of the positive-height array presentation

The original array ideal is saturated under multiplication by the height
variable. Only the transverse period rods are imposed; no normal period
relation is added. Its polynomial quotient therefore injects into the
corresponding Laurent quotient.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

















































theorem regionChargeToArrayLaurent_finiteRegion (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4)
    (U : Finset (Site 4)) :
    regionChargeToArrayLaurent P M i (finiteRegionCharge P U) =
      Ideal.Quotient.mk (laurentRelationIdeal P M i)
        (∑ u ∈ U, LaurentPolynomial.C (faceChargeMonomial (periodPalette M) (Fin.removeNth i u)) *
          LaurentPolynomial.T (u i)) := by
  rw [finiteRegionCharge, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [regionChargeToArrayLaurent_mk, baseHeightLaurentHom_monomial]













end ContinuousRectangleTilings.ProjectedArray

end

/-!
# Polynomial charges of actual fat array prisms

The transverse footprint keeps its literal physical size. Its period-base
charge and every actual normal endpoint are mapped to the array polynomial.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}

theorem regionChargeToArrayLaurent_extruded (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4)
    (start : ℤ) (L : ℕ) (F : Finset (Site 3)) :
    regionChargeToArrayLaurent P M i (finiteRegionCharge P (extrudedRegion i start L F)) =
      Ideal.Quotient.mk (laurentRelationIdeal P M i)
        (LaurentPolynomial.C (finiteRegionCharge (periodPalette M) F) *
          LaurentPolynomial.T start * geometricFactor (LaurentPolynomial.T 1) L) := by
  rw [regionChargeToArrayLaurent_finiteRegion, extrudedRegion,
    Finset.sum_image (fun p _ q _ h => extrusionPoint_injective i start h), Finset.sum_product]
  congr 1
  simp only [extrusionPoint, Fin.removeNth_insertNth, Fin.insertNth_apply_same]
  simp_rw [LaurentPolynomial.T_add, ← Finset.sum_mul, ← mul_assoc]
  rw [← Finset.mul_sum]
  have hheight : (∑ k : Fin L, (LaurentPolynomial.T (k.val : ℤ) : LaurentPolynomial (Base M))) =
      geometricFactor (LaurentPolynomial.T 1) L := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (LaurentPolynomial.T (k : ℤ) : LaurentPolynomial (Base M)))]
    simp [geometricFactor, LaurentPolynomial.T_pow]
  rw [hheight, finiteRegionCharge, map_sum]
  rfl













end ContinuousRectangleTilings.ProjectedArray

end

/-! Charge conservation across a literal periodic array movie and its final cap. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

/-- A side-channel prism vanishes in the array quotient when its literal
transverse base has zero period charge. Its movie-axis interval is arbitrary. -/
theorem mappedCharge_extruded_periodicSide (M : ℕ+) (i : Fin 4) (F : HalfOpenLatticeBox 3)
    (hF : ∀ j, F.lower j ≤ F.upper j) (j : Fin 3)
    (hSide : ((M : ℕ) : ℤ) ∣ F.upper j - F.lower j) (start : ℤ) (height : ℕ) :
    regionChargeToArrayLaurent P M i (finiteRegionCharge P (extrudedRegion i start height F.finsetCells)) = 0 := by
  have hCharge := (periodPalette_twoAxisCondition M).finiteRegionCharge_periodicSide_three
    (M : ℕ) (periodPalette_side_dvd M) F hF j hSide
  rw [regionChargeToArrayLaurent_extruded, hCharge, map_zero, zero_mul, zero_mul, map_zero]







end ContinuousRectangleTilings.ProjectedArray

end

/-! Reverse a positive literal array stage without moving any base anchor. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}

namespace ArrayBoundary



theorem timeReverse_height_of_mem (A : ArrayBoundary P movie scale) (height : ℕ)
    {p : ArrayCarrier P} (hp : p ∈ A.carriers) : (A.timeReverse height).height p = height - A.height p := by
  classical
  simp [timeReverse, hp]



theorem Fits.timeReverse {A : ArrayBoundary P movie scale} {height : ℕ} (hA : A.Fits base height) :
    (A.timeReverse height).Fits base height := by
  intro p hp
  change p ∈ A.carriers at hp
  refine ⟨?_, (hA p hp).2⟩
  rw [A.timeReverse_height_of_mem height hp]
  exact Nat.sub_le _ _

theorem timeReverse_below (A : ArrayBoundary P movie scale) (start : ℤ) (height : ℕ)
    (hFit : ∀ p ∈ A.carriers, A.height p ≤ height) :
    (A.timeReverse height).below start = reflectRegion movie (start + start + (height : ℤ)) (A.above start height) := by
  unfold ArrayBoundary.below ArrayBoundary.above arrayInputPrefix arrayOutputTail
  rw [reflectRegion_biUnion]
  apply Finset.biUnion_congr rfl
  intro p hp
  rw [reflectRegion_movie_extruded]
  have hEnd : start + start + (height : ℤ) - (start + (A.height p : ℤ) + ((height - A.height p : ℕ) : ℤ)) = start := by
    rw [Nat.cast_sub (hFit p hp)]
    ring
  change extrudedRegion movie start ((A.timeReverse height).height p) _ =
    extrudedRegion movie (start + start + (height : ℤ) -
      (start + (A.height p : ℤ) + ((height - A.height p : ℕ) : ℤ))) (height - A.height p) _
  rw [A.timeReverse_height_of_mem height hp, hEnd]
  rfl

theorem timeReverse_above (A : ArrayBoundary P movie scale) (start : ℤ) (height : ℕ)
    (hFit : ∀ p ∈ A.carriers, A.height p ≤ height) :
    (A.timeReverse height).above start height = reflectRegion movie (start + start + (height : ℤ)) (A.below start) := by
  unfold ArrayBoundary.below ArrayBoundary.above arrayInputPrefix arrayOutputTail
  rw [reflectRegion_biUnion]
  apply Finset.biUnion_congr rfl
  intro p hp
  rw [reflectRegion_movie_extruded]
  have hEnd : start + ((height - A.height p : ℕ) : ℤ) =
      start + start + (height : ℤ) - (start + (A.height p : ℤ)) := by
    rw [Nat.cast_sub (hFit p hp)]
    ring
  change extrudedRegion movie (start + ((A.timeReverse height).height p : ℤ))
      (height - (A.timeReverse height).height p) _ =
    extrudedRegion movie (start + start + (height : ℤ) - (start + (A.height p : ℤ))) (A.height p) _
  rw [A.timeReverse_height_of_mem height hp, Nat.sub_sub_self (hFit p hp), hEnd]
  rfl

end ArrayBoundary

namespace PositiveArrayStage

/-- Running a positively tiled array stage backward complements each
height and preserves every literal base anchor. -/
theorem timeReverse {A B : ArrayBoundary P movie scale} {reserve : Finset (Site 4)} {start : ℤ} {height : ℕ}
    (h : PositiveArrayStage base A B reserve start height) :
    PositiveArrayStage base (B.timeReverse height) (A.timeReverse height)
      (reflectRegion movie (start + start + (height : ℤ)) reserve) start height := by
  let c := start + start + (height : ℤ)
  have hBase : reflectRegion movie c (extrudedRegion movie start height base) =
      extrudedRegion movie start height base := by
    rw [reflectRegion_movie_extruded]
    congr 1
    dsimp [c]
    ring
  have hA := A.timeReverse_above start height (fun p hp => (h.inputFits p hp).1)
  have hB := B.timeReverse_below start height (fun p hp => (h.outputFits p hp).1)
  change (A.timeReverse height).above start height = reflectRegion movie c (A.below start) at hA
  change (B.timeReverse height).below start = reflectRegion movie c (B.above start height) at hB
  refine ⟨h.outputFits.timeReverse, h.inputFits.timeReverse, ?_, ?_, ?_, ?_⟩
  · rw [← hBase]
    exact reflectRegion_subset movie c h.reserveSubset
  · rw [hA, hB]
    exact reflectRegion_disjoint movie c h.boundaryDisjoint.symm
  · rw [hA, hB, ← reflectRegion_union, Finset.union_comm]
    exact reflectRegion_disjoint movie c h.reserveDisjoint
  · have ht := h.positive.reflect movie c
    rw [reflectRegion_sdiff, hBase, reflectRegion_union, reflectRegion_union, ← hA, ← hB] at ht
    rwa [Finset.union_comm ((A.timeReverse height).above start height)] at ht

end PositiveArrayStage
end ContinuousRectangleTilings.ProjectedArray

end

/-! The parallel array word uses one index per persistent physical track. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}





namespace ArrayTrack











theorem after_tile_anchor (i : Fin 4) (t : ArrayTrack P) :
    (t.after i).tile = t.source.tile ∧ (t.after i).anchor = t.source.anchor := by
  by_cases h : t.kind = .update <;> simp [after, h, heightUpdate]











end ArrayTrack
end ContinuousRectangleTilings.ProjectedArray

end

/-! Periodic array strips exactly cover a rectangular machine room. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

theorem arrayGridStrip_lower (B : HalfOpenLatticeBox 3) (axis : Fin 3) (width s : ℕ) :
    (arrayGridStrip B axis width s).lower axis = B.lower axis + (s : ℤ) * (width : ℤ) := by
  simp [arrayGridStrip, HalfOpenLatticeBox.axisSlab]

theorem arrayGridStrip_upper (B : HalfOpenLatticeBox 3) (axis : Fin 3) (width s : ℕ) :
    (arrayGridStrip B axis width s).upper axis = B.lower axis + ((s : ℤ) + 1) * (width : ℤ) := by
  simp [arrayGridStrip, HalfOpenLatticeBox.axisSlab]

theorem arrayGridStrip_width (B : HalfOpenLatticeBox 3) (axis : Fin 3) (width s : ℕ) (j : Fin 3) :
    (arrayGridStrip B axis width s).upper j - (arrayGridStrip B axis width s).lower j =
      if j = axis then (width : ℤ) else B.upper j - B.lower j := by
  by_cases h : j = axis
  · subst j
    simp [arrayGridStrip_lower, arrayGridStrip_upper, add_mul]
  · simp [arrayGridStrip, HalfOpenLatticeBox.axisSlab, Function.update_of_ne h, h]







end ContinuousRectangleTilings.ProjectedArray

end

/-! Retain the exact event and cap anchors while placing internal tracks. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

theorem ArrayTrack.birthRow_eq_zero_iff (M : ℕ+) (p : ArrayTrack P) :
    p.birthRow M = 0 ↔ p.kind = .input := by
  by_cases h : p.kind = .input <;> simp [birthRow, h]

theorem ArrayTrack.deathColumn_eq_zero_iff (M : ℕ+) (i : Fin 4) (p : ArrayTrack P) :
    p.deathColumn M i = 0 ↔ p.kind = .output := by
  by_cases h : p.kind = .output <;> simp [deathColumn, h]





end ContinuousRectangleTilings.ProjectedArray

end

/-! Compose a finite chronological movie with literal array boundaries. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}

namespace ArrayBoundary



theorem PhaseMatched.shiftHeight_left {M H : ℕ} {A B : ArrayBoundary P movie scale}
    (h : PhaseMatched M A B) (hH : M ∣ H) : PhaseMatched M (A.shiftHeight H) B := by
  refine ⟨h.1, fun p hp => ?_⟩
  have h0 : Nat.ModEq M H 0 := (Nat.modEq_zero_iff_dvd).mpr hH
  simpa only [ArrayBoundary.shiftHeight, zero_add] using h0.add (h.2 p hp)

end ArrayBoundary

namespace PositiveArrayStage





end PositiveArrayStage
end ContinuousRectangleTilings.ProjectedArray

end

/-! Exact zero-phase interfaces and the three-stage array movie. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}

namespace ArrayBoundary





end ArrayBoundary

namespace PositiveArrayStage







/-- The first and third stages handle the neutral rows and the middle
performs all individual updates. The output support is exactly the final
stage's literal tail after the accumulated time shift. -/
theorem append_parallelMovie {A₁ B₁ A₂ B₂ A₃ B₃ : ArrayBoundary P movie scale}
    {R₁ R₂ R₃ : Finset (Site 4)} {start : ℤ} {H K L M : ℕ}
    (first : PositiveArrayStage base A₁ B₁ R₁ start H)
    (updates : PositiveArrayStage base A₂ B₂ R₂ (start + (H : ℤ)) K)
    (last : PositiveArrayStage base A₃ B₃ R₃ (start + ((H + K : ℕ) : ℤ)) L)
    (hM : ∀ T ∈ P, (T movie : ℕ) ∣ M) (hH : M ∣ H) (hK : M ∣ K)
    (hFirst : ArrayBoundary.PhaseMatched M B₁ A₂) (hLast : ArrayBoundary.PhaseMatched M B₂ A₃) :
    PositiveArrayStage base A₁ (B₃.shiftHeight (H + K)) ((R₁ ∪ R₂) ∪ R₃) start (H + K + L) := by
  exact (first.append updates hM hH hFirst).append last hM (dvd_add hH hK) (hLast.shiftHeight_left hH)

end PositiveArrayStage
end ContinuousRectangleTilings.ProjectedArray

end

/-! Phase compatibility of the literal array keys at a movie cut. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.ArrayBoundary

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

theorem carriers_eq_image_of_indexed {ι : Type*} (A : ArrayBoundary P movie scale)
    (I : Finset ι) (a : ι → ArrayCarrier P)
    (hCard : A.carriers.card = I.card)
    (hInjective : Set.InjOn a (I : Set ι))
    (hRead : ∀ j ∈ I, a j ∈ A.carriers) :
    A.carriers = I.image a := by
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    exact hRead j hj
  · exact le_of_eq (hCard.trans (Finset.card_image_of_injOn hInjective).symm)



end ContinuousRectangleTilings.ProjectedArray.ArrayBoundary

end

/-! The central stage acts on the actual set of upward tracks. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}



/-- Reflect the selected set directly in the two physical interfaces:
the copied keys and positions agree and each selected normal side is
filled by one original tile repeated over its array footprint. -/
theorem TwoAxisCondition.exists_periodicRoom_selectedArrayUpdates_four (hP : TwoAxisCondition P)
    (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ scale : ℕ, minimum ≤ scale → ∀ maxCount : ℕ, ∃ gap room : ℕ,
        ∀ (B : HalfOpenLatticeBox 3) (A : ArrayBoundary P movie scale)
          (selected : Finset (ArrayCarrier P)) (start : ℤ) (H : ℕ),
        (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
        (∀ j, (M : ℤ) ∣ B.upper j - B.lower j) →
        A.carriers.card ≤ maxCount →
        (∀ p ∈ A.carriers, ∀ j,
          B.lower j + (gap : ℤ) ≤ (arrayFootprint movie (A.atom p) scale).lower j ∧
          (arrayFootprint movie (A.atom p) scale).upper j + (gap : ℤ) ≤ B.upper j) →
        ((A.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
          (arrayFootprint movie (A.atom p) scale).SeparatedBy
            (arrayFootprint movie (A.atom q) scale) (gap : ℤ)) →
        (M : ℕ) ∣ H → 2 * (M : ℕ) ≤ H →
        (∀ p ∈ A.carriers, A.height p < (M : ℕ)) →
        PositiveArrayStage B.finsetCells A (A.upwardBy (ArrayBoundary.incrementSelected (movie := movie) selected))
          ∅ start H := by
  obtain ⟨D, hD, hRoom⟩ := exists_periodicRoom_arrayUpdates_four hP movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, hRoom⟩ := hRoom M hM hDM
  refine ⟨minimum, hMin, fun scale hs maxCount => ?_⟩
  obtain ⟨gap, room, hFill⟩ := hRoom scale hs maxCount
  refine ⟨gap, room, ?_⟩
  intro B A selected start H hWidth hPeriod hCount hMargin hSeparated hH hLength hHeight
  apply hFill B A _ start H hWidth hPeriod hCount hMargin hSeparated hH
  · intro p hp
    have hSide := Nat.le_of_dvd M.pos (hM p.1.val p.1.property movie)
    have h := hHeight p hp
    by_cases hi : p ∈ selected <;> simp only [ArrayBoundary.incrementSelected, hi, if_true, if_false] <;> omega
  · intro p _
    by_cases hi : p ∈ selected <;> simp [ArrayBoundary.incrementSelected, hi]

end ContinuousRectangleTilings.ProjectedArray

end

/-! Footprint neutrality for the actual placed birth rows and death columns. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}

theorem footprintCharge_sum_zero_of_neutral_indexed {ι : Type*} (M : ℕ+) (i : Fin 4)
    (I : Finset ι) (a : ι → Atom P) (k : ℕ) (hk : 0 < k)
    (hHeight : ∀ j ∈ I, (a j).height = k)
    (hZero : inventoryCharge M i (placedArrayInventory I a) = 0) :
    ∑ j ∈ I, footprintCharge M i (a j) = 0 := by
  classical
  let row := placedArrayInventory I a
  have hLen : ∀ p ∈ row, p.height = k := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hp
    exact hHeight j hj
  have hH := neutral_inventory_heightRow M i row hZero (k - 1)
  have hk' : k - 1 + 1 = k := by omega
  rw [hk', Multiset.filter_eq_self.mpr hLen] at hH
  change ((I.val.map a).map (footprintCharge M i)).sum = 0 at hH
  rw [Multiset.map_map] at hH
  exact hH

/-- The placed footprints of each nonzero birth residue and death
residue have zero period-base charge, including their anchor phases. -/
theorem ArrayTrack.indexed_footprintRows_neutral {ι : Type*} (M : ℕ+) (i : Fin 4)
    (I : Finset ι) (t : ι → ArrayTrack P) (a : ι → Atom P)
    (T : Multiset (ArrayTrack P)) (hT : I.val.map t = T)
    (hPhase : ∀ j ∈ I, footprintCharge M i (a j) = footprintCharge M i (t j).source)
    (hZero : ∀ k : Fin (M : ℕ),
      inventoryCharge M i (phaseHeightRow M (ArrayTrack.birthInventory T) k) = 0 ∧
      inventoryCharge M i (phaseHeightRow M (ArrayTrack.deathInventory T M i) k) = 0)
    (k : Fin (M : ℕ)) (hk : 0 < k.val) :
    (∑ j ∈ I with (t j).kind ≠ .input ∧ (t j).source.height = k.val, footprintCharge M i (a j)) = 0 ∧
    (∑ j ∈ I with (t j).kind ≠ .output ∧ ((t j).after i).height % (M : ℕ) = k.val,
      footprintCharge M i (a j)) = 0 := by
  classical
  let B := I.filter fun j => (t j).kind ≠ .input ∧ (t j).source.height = k.val
  let D := I.filter fun j => (t j).kind ≠ .output ∧ ((t j).after i).height % (M : ℕ) = k.val
  let aa (j : ι) := (t j).source
  let bb (j : ι) := ((t j).after i).heightResidue M
  have hb : phaseHeightRow M (ArrayTrack.birthInventory T) k = placedArrayInventory B aa := by
    rw [← hT]
    simp only [phaseHeightRow, ArrayTrack.birthInventory, Multiset.filter_map, Function.comp_def,
      Multiset.map_map, placedArrayInventory, B, aa, Finset.filter_val, Multiset.filter_filter]
    congr 1
    ext j
    simp only [Multiset.count_filter, and_comm]
  have hd : phaseHeightRow M (ArrayTrack.deathInventory T M i) k = placedArrayInventory D bb := by
    rw [← hT]
    simp only [phaseHeightRow, ArrayTrack.deathInventory, Multiset.filter_map, Function.comp_def,
      Multiset.map_map, placedArrayInventory, D, bb, Finset.filter_val, Multiset.filter_filter, Atom.heightResidue]
    congr 1
    ext j
    simp only [Multiset.count_filter, and_comm]
  have bZero := footprintCharge_sum_zero_of_neutral_indexed M i B aa k.val hk
    (fun j hj => (Finset.mem_filter.mp hj).2.2) (hb ▸ (hZero k).1)
  have dZero := footprintCharge_sum_zero_of_neutral_indexed M i D bb k.val hk
    (fun j hj => (Finset.mem_filter.mp hj).2.2) (hd ▸ (hZero k).2)
  constructor
  · change (∑ j ∈ B, footprintCharge M i (a j)) = 0
    rw [← bZero]
    exact Finset.sum_congr rfl (fun j hj => hPhase j (Finset.mem_filter.mp hj).1)
  · change (∑ j ∈ D, footprintCharge M i (a j)) = 0
    rw [← dZero]
    apply Finset.sum_congr rfl
    intro j hj
    have hP := hPhase j (Finset.mem_filter.mp hj).1
    rw [hP]
    have h := (t j).after_tile_anchor i
    simp only [bb, footprintCharge, Atom.heightResidue, h.1, h.2]


/-- One fixed period-multiple height works for the birth, update, and
death stages. All nonzero residues admit an interior representative with
the same prescribed clearance on both sides. -/
theorem exists_parallelArrayMovie_height (M : ℕ+) (pad : ℕ) :
    ∃ offset H : ℕ, (M : ℕ) ∣ offset ∧ (M : ℕ) ∣ H ∧ 2 * (M : ℕ) ≤ H ∧
      ∀ r < (M : ℕ),
        pad ≤ offset + r ∧ offset + r + pad ≤ H ∧ Nat.ModEq (M : ℕ) (offset + r) r := by
  let offset := (pad + 1) * (M : ℕ)
  let H := 2 * offset + 2 * (M : ℕ)
  have hOffset : (M : ℕ) ∣ offset := dvd_mul_left _ _
  have hRoom : pad + 1 ≤ offset := by
    have h : 1 ≤ (M : ℕ) := M.pos
    simpa only [offset, Nat.mul_one] using Nat.mul_le_mul_left (pad + 1) h
  have hH : (M : ℕ) ∣ H := dvd_add (dvd_mul_of_dvd_right hOffset _) (dvd_mul_left _ _)
  refine ⟨offset, H, hOffset, hH, by dsimp [H]; omega, ?_⟩
  intro r hr
  refine ⟨by omega, ?_, ?_⟩
  · dsimp [H]
    omega
  · simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr hOffset).add (Nat.ModEq.refl r)

end ContinuousRectangleTilings.ProjectedArray

end

/-! Read the exact track inventories from the two projected partitions. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}

theorem ArrayTrack.birthRow_eq_succ_iff (M : ℕ+) (p : ArrayTrack P) (r : Fin (M : ℕ))
    (h : p.source.height < (M : ℕ)) :
    p.birthRow M = r.succ ↔ p.kind ≠ .input ∧ p.source.height = r.val := by
  by_cases hI : p.kind = .input
  · rw [birthRow, if_pos hI]
    exact ⟨fun h => (Fin.succ_ne_zero r h.symm).elim, fun h => (h.1 hI).elim⟩
  · simp [birthRow, hI, Nat.mod_eq_of_lt h, Fin.ext_iff]

theorem ArrayTrack.deathColumn_eq_succ_iff (M : ℕ+) (i : Fin 4) (p : ArrayTrack P) (r : Fin (M : ℕ)) :
    p.deathColumn M i = r.succ ↔ p.kind ≠ .output ∧ (p.after i).height % (M : ℕ) = r.val := by
  by_cases hO : p.kind = .output
  · rw [deathColumn, if_pos hO]
    exact ⟨fun h => (Fin.succ_ne_zero r h.symm).elim, fun h => (h.1 hO).elim⟩
  · simp [deathColumn, hO, Fin.ext_iff]

/-- Every active geometric strip inherits the exact zero footprint sum
for its own row, with literal input and output slots distinguished. -/
theorem ArrayTrack.gridStrips_neutral {ι : Type*} (M : ℕ+) (i : Fin 4)
    (I : Finset ι) (t : ι → ArrayTrack P) (a : ι → Atom P) (T : Multiset (ArrayTrack P))
    (hT : I.val.map t = T) (hSource : ∀ j ∈ I, (t j).source.height < (M : ℕ))
    (hCharge : ∀ j ∈ I, footprintCharge M i (a j) = footprintCharge M i (t j).source)
    (hZero : ∀ k : Fin (M : ℕ),
      inventoryCharge M i (phaseHeightRow M (ArrayTrack.birthInventory T) k) = 0 ∧
      inventoryCharge M i (phaseHeightRow M (ArrayTrack.deathInventory T M i) k) = 0)
    (r : Fin (M : ℕ)) (hr : 0 < r.val) :
    (∑ j ∈ I with (t j).birthRow M = r.succ, footprintCharge M i (a j)) = 0 ∧
    (∑ j ∈ I with (t j).deathColumn M i = r.succ, footprintCharge M i (a j)) = 0 := by
  obtain ⟨hB, hD⟩ := ArrayTrack.indexed_footprintRows_neutral M i I t a T hT hCharge hZero r hr
  have hBirth : I.filter (fun j => (t j).birthRow M = r.succ) =
      I.filter (fun j => (t j).kind ≠ .input ∧ (t j).source.height = r.val) := by
    ext j
    simp only [Finset.mem_filter]
    exact and_congr_right (fun hj => (t j).birthRow_eq_succ_iff M r (hSource j hj))
  have hDeath : I.filter (fun j => (t j).deathColumn M i = r.succ) =
      I.filter (fun j => (t j).kind ≠ .output ∧ ((t j).after i).height % (M : ℕ) = r.val) := by
    ext j
    simp only [Finset.mem_filter, ArrayTrack.deathColumn_eq_succ_iff]
  exact ⟨by rwa [hBirth], by rwa [hDeath]⟩

end ContinuousRectangleTilings.ProjectedArray

end

/-! Match the actual carrier keys across the joint array update. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

theorem ArrayBoundary.arrayCarrier_injOn {ι : Type*} (I : Finset ι) (a : ι → Atom P)
    (hScale : 0 < scale)
    (hDis : (I : Set ι).PairwiseDisjoint (fun p => (arrayFootprint movie (a p) scale).finsetCells)) :
    Set.InjOn (fun p => ((a p).tile, (a p).anchor)) (I : Set ι) := by
  intro p hp q hq hEq
  by_contra hn
  have hAnchor (j : ι) : (a j).anchor ∈ (arrayFootprint movie (a j) scale).finsetCells := by
    apply ((arrayFootprint movie (a j) scale).mem_finsetCells_iff _).mpr
    intro t
    change (a j).anchor t ≤ (a j).anchor t ∧
      (a j).anchor t < (a j).anchor t + ((scale * (deleteAxisBox movie (a j).tile.val t : ℕ) : ℕ) : ℤ)
    exact ⟨le_rfl, lt_add_of_pos_right _ (by exact_mod_cast Nat.mul_pos hScale (deleteAxisBox movie (a j).tile.val t).pos)⟩
  have ha : (a p).anchor = (a q).anchor := congrArg Prod.snd hEq
  have hQ : (a p).anchor ∈ (arrayFootprint movie (a q) scale).finsetCells := by rw [ha]; exact hAnchor q
  exact Finset.disjoint_left.mp (hDis hp hq hn) (hAnchor p) hQ

/-- Index the same literal arrays before and after the joint update.
Every selected array gains the normal side of its own original tile. -/
theorem exists_literalArrayTrackUpdateBoundary {ι : Type*}
    (I : Finset ι) (t : ι → ArrayTrack P) (a : ι → Atom P)
    (hScale : 0 < scale)
    (hDis : (I : Set ι).PairwiseDisjoint (fun p => (arrayFootprint movie (a p) scale).finsetCells))
    (hRead : ∀ p ∈ I, (a p).tile = (t p).source.tile ∧ (a p).height = (t p).source.height) :
    let key := fun p => ((a p).tile, (a p).anchor)
    let selected := (I.filter fun p => (t p).kind = .update).image key
    ∃ A : ArrayBoundary P movie scale,
      let Z := A.upwardBy (ArrayBoundary.incrementSelected (movie := movie) selected)
      A.carriers = I.image key ∧ Z.carriers = I.image key ∧
      (∀ p ∈ I, A.atom (key p) = a p ∧ Z.height (key p) = ((t p).after movie).height) ∧
      (∀ p ∈ A.carriers, ∃ j ∈ I, A.atom p = a j) := by
  classical
  intro key selected
  obtain ⟨A, hCounts, hAtoms, _, _, hAll⟩ := ArrayBoundary.exists_of_placed I a hScale hDis
  have hInj : Set.InjOn key (I : Set ι) := ArrayBoundary.arrayCarrier_injOn I a hScale hDis
  have hA := A.carriers_eq_image_of_indexed I key hCounts hInj (fun p hp => (hAtoms p hp).1)
  refine ⟨A, hA, hA, ?_, hAll⟩
  intro p hp
  refine ⟨(hAtoms p hp).2, ?_⟩
  have hH := (congrArg Atom.height (hAtoms p hp).2).trans (hRead p hp).2
  have hTile := (hRead p hp).1
  have hSelect : key p ∈ selected ↔ (t p).kind = .update := by
    constructor
    · intro h
      obtain ⟨q, hq, he⟩ := Finset.mem_image.mp h
      have hqr := Finset.mem_filter.mp hq
      rw [← hInj hqr.1 hp he]
      exact hqr.2
    · intro h
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, h⟩, rfl⟩
  change A.height (key p) + ArrayBoundary.incrementSelected (movie := movie) selected (key p) =
    ((t p).after movie).height
  change A.height (key p) = _ at hH
  rw [hH]
  by_cases h : (t p).kind = .update
  · have hs := hSelect.mpr h
    simp only [ArrayBoundary.incrementSelected, hs, if_pos, ArrayTrack.after, h, heightUpdate]
    change (t p).source.height + (↑((a p).tile.val movie) : ℕ) =
      (t p).source.height + (↑((t p).source.tile.val movie) : ℕ)
    rw [hTile]
  · have hs : key p ∉ selected := fun hq => h (hSelect.mp hq)
    simp [ArrayBoundary.incrementSelected, hs, ArrayTrack.after, h]

end ContinuousRectangleTilings.ProjectedArray

end

/-! Literal phase representatives for both orientations of the array room. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}



theorem parallelArrayStripMode_zero (M : ℕ+) (literal : ℕ → ℕ) :
    parallelArrayStripMode M literal 0 = none := by simp [parallelArrayStripMode]

theorem parallelArrayStripMode_succ (M : ℕ+) (literal : ℕ → ℕ) (r : Fin (M : ℕ)) :
    parallelArrayStripMode M literal r.succ = some (if r.val = 0 then 0 else literal r.val) := by
  simp [parallelArrayStripMode]

theorem ArrayTrack.birthMode_height_phase (M : ℕ+) (t : ArrayTrack P) (offset : ℕ)
    (hOffset : (M : ℕ) ∣ offset) (hHeight : t.source.height < (M : ℕ)) :
    Nat.ModEq (M : ℕ) ((parallelArrayStripMode M (offset + ·) (t.birthRow M)).getD t.source.height)
      t.source.height := by
  by_cases hInput : t.kind = .input
  · rw [(t.birthRow_eq_zero_iff M).mpr hInput, parallelArrayStripMode_zero]
    exact Nat.ModEq.refl _
  · let r : Fin (M : ℕ) := ⟨t.source.height, hHeight⟩
    have hr : t.birthRow M = r.succ := (t.birthRow_eq_succ_iff M r hHeight).mpr ⟨hInput, rfl⟩
    rw [hr, parallelArrayStripMode_succ]
    change Nat.ModEq (M : ℕ) (if t.source.height = 0 then 0 else offset + t.source.height) t.source.height
    by_cases h : t.source.height = 0
    · simp [h, Nat.ModEq.refl]
    · rw [if_neg h]
      simpa only [zero_add] using hOffset.modEq_zero_nat.add (Nat.ModEq.refl t.source.height)

theorem ArrayTrack.deathMode_height_phase (M : ℕ+) (i : Fin 4) (t : ArrayTrack P) (offset H : ℕ)
    (hOff : (M : ℕ) ∣ offset) (hH : (M : ℕ) ∣ H) (hRange : offset + (M : ℕ) ≤ H) :
    let residue := (t.after i).height % (M : ℕ)
    let mirrored := (parallelArrayStripMode M (fun r => H - (offset + r)) (t.deathColumn M i)).getD
      (H - residue)
    Nat.ModEq (M : ℕ) (H - mirrored) (t.after i).height := by
  intro residue mirrored
  have hr : residue < (M : ℕ) := Nat.mod_lt _ M.pos
  have he : Nat.ModEq (M : ℕ) residue (t.after i).height := Nat.mod_mod _ _
  by_cases hOut : t.kind = .output
  · have ho := (t.deathColumn_eq_zero_iff M i).mpr hOut
    have hRead : mirrored = H - residue := by simp only [mirrored, ho, parallelArrayStripMode_zero, Option.getD_none]
    rw [hRead, Nat.sub_sub_self (by omega)]
    exact he
  · let r : Fin (M : ℕ) := ⟨residue, hr⟩
    have hs : t.deathColumn M i = r.succ := (t.deathColumn_eq_succ_iff M i r).mpr ⟨hOut, rfl⟩
    by_cases hz : residue = 0
    · have hRead : mirrored = 0 := by
        simp only [mirrored, hs, parallelArrayStripMode_succ, r, hz, if_true, Option.getD_some]
      rw [hRead, Nat.sub_zero]
      exact hH.modEq_zero_nat.trans (hz ▸ he)
    · have hRead : mirrored = H - (offset + residue) := by
        simp only [mirrored, hs, parallelArrayStripMode_succ, r, hz, if_false, Option.getD_some]
      rw [hRead, Nat.sub_sub_self (by omega)]
      exact (by simpa only [zero_add] using hOff.modEq_zero_nat.add (Nat.ModEq.refl residue) :
        Nat.ModEq (M : ℕ) (offset + residue) residue).trans he

end ContinuousRectangleTilings.ProjectedArray

end

/-! Join the actual birth, simultaneous update, and reflected death stages. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

theorem ArrayBoundary.PhaseMatched.of_common_keys {ι : Type*} {M : ℕ}
    {X Y : ArrayBoundary P movie scale} (I : Finset ι) (key : ι → ArrayCarrier P)
    (hX : X.carriers = I.image key) (hY : Y.carriers = I.image key)
    (hMatch : ∀ j ∈ I, Nat.ModEq M (X.height (key j)) (Y.height (key j))) :
    ArrayBoundary.PhaseMatched M X Y := by
  refine ⟨hX.trans hY.symm, ?_⟩
  intro p hp
  rw [hX] at hp
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
  exact hMatch j hj



end ContinuousRectangleTilings.ProjectedArray

end

/-! Literal port inventories retaining protected widths and actual row sources. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical



theorem projectedLatticeBox_reflect_movie (B : HalfOpenLatticeBox 4) (movie : Fin 4) (center : ℤ) :
    projectedLatticeBox (B.reflect movie center) movie = projectedLatticeBox B movie := by
  apply HalfOpenLatticeBox.ext <;> funext j <;>
    simp [projectedLatticeBox, Fin.removeNth, HalfOpenLatticeBox.reflect]

theorem LiteralMoviePorts.reflect_protected_widths {M : ℕ+} {movie : Fin 4} {face : ℤ}
    {C upper bound : ℕ} {cells : Finset (Site 4)} (S : LiteralMoviePorts M movie face upper bound true cells)
    (center G : ℤ)
    (hWidths : ∀ j k, k ≠ S.normal j → (C : ℤ) ≤ (S.box j).upper k - (S.box j).lower k ∧
      (S.box j).upper k - (S.box j).lower k < (C : ℤ) + (M : ℤ))
    (hApart : Pairwise fun j k => (projectedLatticeBox (S.box j) movie).SeparatedBy
      (projectedLatticeBox (S.box k) movie) G) :
    (∀ j k, k ≠ (S.reflect center).normal j →
      (C : ℤ) ≤ ((S.reflect center).box j).upper k - ((S.reflect center).box j).lower k ∧
      ((S.reflect center).box j).upper k - ((S.reflect center).box j).lower k < (C : ℤ) + (M : ℤ)) ∧
    Pairwise (fun j k => (projectedLatticeBox ((S.reflect center).box j) movie).SeparatedBy
      (projectedLatticeBox ((S.reflect center).box k) movie) G) := by
  constructor
  · intro j k hk
    have hh := hWidths j k hk
    change (C : ℤ) ≤ ((S.box j).reflect movie center).upper k - ((S.box j).reflect movie center).lower k ∧
      ((S.box j).reflect movie center).upper k - ((S.box j).reflect movie center).lower k < (C : ℤ) + (M : ℤ)
    by_cases he : k = movie
    · subst k
      simp only [HalfOpenLatticeBox.reflect, Function.update_self]
      constructor <;> omega
    · simpa only [LiteralMoviePorts.reflect, HalfOpenLatticeBox.reflect, Function.update_of_ne he] using hh
  · intro j k hn
    change (projectedLatticeBox ((S.box j).reflect movie center) movie).SeparatedBy
      (projectedLatticeBox ((S.box k).reflect movie center) movie) G
    simpa only [projectedLatticeBox_reflect_movie] using hApart hn

end ContinuousRectangleTilings.ProjectedArray

end

/-! The two emitting ends of the array machine can enclose a longer
periodic middle, whose array updates occupy only their original tracks. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}



namespace ParallelArrayMovieParts

variable {M : ℕ+} {base : Finset (Site 3)}
  {A B : ArrayBoundary P movie scale} {F G : Finset (Site 4)}
  {start : ℤ} {H middleHeight : ℕ}

/-- Replace only the physical middle. The same literal join keys still
connect to both outward array stages. -/
theorem replace_middle (X : ParallelArrayMovieParts M base A B F G start H middleHeight)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hH : (M : ℕ) ∣ H) (hMiddle : (M : ℕ) ∣ middleHeight) (reserve : Finset (Site 4))
    (stage : PositiveArrayStage base X.middleInput
      (X.middleInput.upwardBy (ArrayBoundary.incrementSelected (movie := movie) X.updated))
      reserve (start + (H : ℤ)) middleHeight) :
    PositiveArrayStage base A B ((F ∪ reserve) ∪ G) start (H + middleHeight + H) := by
  rw [← X.output_eq]
  exact X.birthStage.append_parallelMovie stage X.deathStage hM hH hMiddle X.birthJoin X.deathJoin

theorem positive (X : ParallelArrayMovieParts M base A B F G start H middleHeight)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hH : (M : ℕ) ∣ H) (hMiddle : (M : ℕ) ∣ middleHeight) :
    PositiveArrayStage base A B (F ∪ G) start (H + middleHeight + H) := by
  simpa only [Finset.union_empty] using X.replace_middle hM hH hMiddle ∅ X.ordinaryMiddle

end ParallelArrayMovieParts

/-- Read the individual congruences at both exposed machine faces. Both
positive outer stages may then be used with a different middle tiling. -/
theorem literalTrackMovie_phaseJoins {ι : Type*}
    {A U V B : ArrayBoundary P movie scale} (I : Finset ι) (t : ι → ArrayTrack P)
    (key : ι → ArrayCarrier P) (M : ℕ+) (offset H : ℕ)
    (hOffset : (M : ℕ) ∣ offset) (hH : (M : ℕ) ∣ H) (hRoom : offset + (M : ℕ) ≤ H)
    (hA : A.carriers = I.image key) (hU : U.carriers = I.image key)
    (hV : V.carriers = I.image key) (hB : B.carriers = I.image key)
    (hSource : ∀ q ∈ I, (t q).source.height < (M : ℕ))
    (hUHeight : ∀ q ∈ I, U.height (key q) = (t q).source.height)
    (hVHeight : ∀ q ∈ I, V.height (key q) = ((t q).after movie).height)
    (hAHeight : ∀ q ∈ I, A.height (key q) =
      (parallelArrayStripMode M (offset + ·) ((t q).birthRow M)).getD (t q).source.height)
    (hBHeight : ∀ q ∈ I, B.height (key q) =
      (parallelArrayStripMode M (fun r => H - (offset + r)) ((t q).deathColumn M movie)).getD
        (H - (((t q).after movie).height % (M : ℕ)))) :
    A.PhaseMatched M U ∧ V.PhaseMatched M (B.timeReverse H) := by
  constructor
  · apply ArrayBoundary.PhaseMatched.of_common_keys I key hA hU
    intro q hq
    rw [hAHeight q hq, hUHeight q hq]
    exact (t q).birthMode_height_phase M offset hOffset (hSource q hq)
  · have hBR : (B.timeReverse H).carriers = I.image key := hB
    apply ArrayBoundary.PhaseMatched.of_common_keys I key hV hBR
    intro q hq
    have hMem : key q ∈ B.carriers := by rw [hB]; exact Finset.mem_image_of_mem _ hq
    rw [hVHeight q hq, B.timeReverse_height_of_mem H hMem, hBHeight q hq]
    exact ((t q).deathMode_height_phase M movie offset H hOffset hH hRoom).symm

end ContinuousRectangleTilings.ProjectedArray

/-! The normal and movie descriptions of literal outgoing ports coincide. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ}
variable {upper bound : ℕ} {forward : Bool} {U : Finset (Site 4)}



















theorem asPeriodicMovieClip_cover (S : LiteralMoviePorts M movie face upper bound forward U) :
    (Finset.univ : Finset (Fin S.count)).biUnion (fun p => (S.asPeriodicMovieClip p).movieCells) = U := by
  simpa only [S.asPeriodicMovieClip_cells] using S.cover

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

end

/-! Place the compiled inward cap on its actual array boundary. -/

set_option autoImplicit false
set_option maxHeartbeats 2450000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}



namespace LiteralMoviePorts

variable {M : ℕ+} {face : ℤ} {upper bound : ℕ} {U : Finset (Site 4)}

theorem reflect_footprint
    (S : LiteralMoviePorts M movie face upper bound true U) (center : ℤ) (p : Fin S.count) :
    (S.reflect center).footprint p = S.footprint p := by
  apply HalfOpenLatticeBox.ext <;> funext j
  · change ((S.box p).reflect movie center).lower (movie.succAbove j) = (S.box p).lower (movie.succAbove j)
    simp only [HalfOpenLatticeBox.reflect, Function.update_of_ne (Fin.succAbove_ne _ _)]
  · change ((S.box p).reflect movie center).upper (movie.succAbove j) = (S.box p).upper (movie.succAbove j)
    simp only [HalfOpenLatticeBox.reflect, Function.update_of_ne (Fin.succAbove_ne _ _)]

end LiteralMoviePorts

end ContinuousRectangleTilings.ProjectedArray

end

/-! Every literal stream contributes zero to the array comparison,
including each cut through a stationary parked lane. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open ProjectedArray

namespace PeriodicMovieClip

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}

theorem mapped_movieCells_charge_zero (C : PeriodicMovieClip M movie) :
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P C.movieCells) = 0 :=
  mappedCharge_extruded_periodicSide M movie C.footprint C.ordered C.normal C.periodic C.start C.width



theorem mapped_charge_biUnion_of_movieClips {ι : Type*}
    (I : Finset ι) (C : ι → PeriodicMovieClip M movie)
    (hApart : (I : Set ι).PairwiseDisjoint fun p => (C p).movieCells) :
    regionChargeToArrayLaurent P M movie
      (finiteRegionCharge P (I.biUnion fun p => (C p).movieCells)) = 0 := by
  have hSum : finiteRegionCharge P (I.biUnion fun p => (C p).movieCells) =
      ∑ p ∈ I, finiteRegionCharge P (C p).movieCells := by
    unfold finiteRegionCharge
    exact Finset.sum_biUnion hApart
  rw [hSum, map_sum]
  exact Finset.sum_eq_zero (fun p _ => (C p).mapped_movieCells_charge_zero)

end PeriodicMovieClip

namespace ProjectedArray.LiteralMoviePorts

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {face : ℤ}
  {upper bound : ℕ} {forward : Bool} {ports : Finset (Site 4)}

theorem mapped_literal_charge_zero (S : LiteralMoviePorts M movie face upper bound forward ports) :
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P ports) = 0 := by
  rw [← S.asPeriodicMovieClip_cover]
  exact PeriodicMovieClip.mapped_charge_biUnion_of_movieClips Finset.univ S.asPeriodicMovieClip
    (by intro p _ q _ hn; simpa only [S.asPeriodicMovieClip_cells] using S.disjoint hn)

end ProjectedArray.LiteralMoviePorts

end ContinuousRectangleTilings

/-! Both actual machine faces clear every unchanged live array track. -/

set_option autoImplicit false
set_option maxHeartbeats 4300000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}

/-- Keep both literal emitting ends and their array keys while choosing the
periodic processing interval between them. -/
theorem exists_guardedParallelArrayMoviePartsOnGrid_countFirst_four_p2mProof_37bf9453ae1f (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ floor : ℕ, ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ minimum H : ℕ, 0 < minimum ∧ 0 < H ∧ (M : ℕ) ∣ H ∧
    ∀ scale : ℕ, minimum ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ maxCount : ℕ, ∃ exportBound : ℕ, ∀ space : ℕ, ∃ gap room : ℕ,
    ∀ {ι : Type} (I : Finset ι) (t : ι → ArrayTrack P) (a : ι → Atom P)
      (B : HalfOpenLatticeBox 3) (width : ℕ) (start : ℤ) (mid : ℕ),
    let key := fun p => ((a p).tile, (a p).anchor)
    let T := I.val.map t
    let row := fun p => arrayGridStrip B 0 width ((t p).birthRow M).val
    let col := fun p => arrayGridStrip B 1 width ((t p).deathColumn M movie).val
    (M : ℕ) ∣ mid → H ≤ mid → I.card ≤ maxCount → 0 < width → (M : ℤ) ∣ (width : ℤ) →
    (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) → room ≤ width →
    (∀ j, (M : ℤ) ∣ B.upper j - B.lower j) →
    (∀ j : Fin 3, j ≠ 2 → B.upper j = B.lower j + (((M : ℕ) + 1 : ℕ) : ℤ) * (width : ℤ)) →
    (∀ p ∈ I, (a p).tile = (t p).source.tile ∧ (a p).height = (t p).source.height ∧
      (t p).source.height < (M : ℕ) ∧ footprintCharge M movie (a p) = footprintCharge M movie (t p).source) →
    (∀ p ∈ I, ∀ j C, (C = row p ∨ C = col p) →
      (C : HalfOpenLatticeBox 3).lower j + (gap : ℤ) ≤ (arrayFootprint movie (a p) scale).lower j ∧
      (arrayFootprint movie (a p) scale).upper j + (gap : ℤ) ≤ C.upper j) →
    ((I : Set ι).Pairwise fun p q => (arrayFootprint movie (a p) scale).SeparatedBy
      (arrayFootprint movie (a q) scale) (gap : ℤ)) →
    (∀ r : Fin (M : ℕ),
      inventoryCharge M movie (phaseHeightRow M (ArrayTrack.birthInventory T) r) = 0 ∧
      inventoryCharge M movie (phaseHeightRow M (ArrayTrack.deathInventory T M movie) r) = 0) →
    ∃ L R : ArrayBoundary P movie scale, ∃ F G : Finset (Site 4),
      L.carriers = (I.filter fun p => (t p).kind = .input).image key ∧
      R.carriers = (I.filter fun p => (t p).kind = .output).image key ∧
      (∀ p ∈ I, (t p).kind = .input → L.height (key p) = (t p).source.height) ∧
      (∀ p ∈ I, (t p).kind = .output →
        R.height (key p) = (H + mid) + (((t p).after movie).height % (M : ℕ))) ∧
      PositiveArrayStage B.finsetCells L R (F ∪ G) start (H + mid + H) ∧
      ∃ X : ParallelArrayMovieParts M B.finsetCells L R F G start H mid,
      X.middleInput.carriers.card ≤ maxCount ∧
      (∀ p ∈ X.middleInput.carriers, X.middleInput.height p < (M : ℕ) ∧
        ∀ j, B.lower j + (space : ℤ) ≤ (arrayFootprint movie (X.middleInput.atom p) scale).lower j ∧
          (arrayFootprint movie (X.middleInput.atom p) scale).upper j + (space : ℤ) ≤ B.upper j) ∧
      ((X.middleInput.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
        (arrayFootprint movie (X.middleInput.atom p) scale).SeparatedBy
          (arrayFootprint movie (X.middleInput.atom q) scale) (space : ℤ)) ∧
      regionChargeToArrayLaurent P M movie (finiteRegionCharge P F) = 0 ∧
      regionChargeToArrayLaurent P M movie (finiteRegionCharge P G) = 0 ∧
      (∃ S : LiteralMoviePorts M movie (start + (H : ℤ)) (C + (M : ℕ)) (((M : ℕ) + 1) * exportBound) true F,
        (∀ j k, k ≠ S.normal j → (C : ℤ) ≤ (S.box j).upper k - (S.box j).lower k ∧
          (S.box j).upper k - (S.box j).lower k < (C : ℤ) + (M : ℤ)) ∧
        Pairwise (fun j k => (projectedLatticeBox (S.box j) movie).SeparatedBy
          (projectedLatticeBox (S.box k) movie) guard) ∧
        (∀ p q, q ∈ X.middleInput.carriers → (S.footprint p).SeparatedBy (arrayFootprint movie (X.middleInput.atom q) scale) (space : ℤ))) ∧
      (∃ S : LiteralMoviePorts M movie (start + ((H + mid : ℕ) : ℤ)) (C + (M : ℕ))
        (((M : ℕ) + 1) * exportBound) false G,
        (∀ j k, k ≠ S.normal j → (C : ℤ) ≤ (S.box j).upper k - (S.box j).lower k ∧
          (S.box j).upper k - (S.box j).lower k < (C : ℤ) + (M : ℤ)) ∧
        Pairwise (fun j k => (projectedLatticeBox (S.box j) movie).SeparatedBy
          (projectedLatticeBox (S.box k) movie) guard) ∧
        (∀ p q, q ∈ X.middleInput.carriers → (S.footprint p).SeparatedBy (arrayFootprint movie (X.middleInput.atom q) scale) (space : ℤ))) := by
  classical
  obtain ⟨D₁, hD₁, compile⟩ := exists_guardedArrayGridStrips_countFirst_four hP movie
  obtain ⟨D₂, _, update⟩ := TwoAxisCondition.exists_periodicRoom_selectedArrayUpdates_four hP movie
  refine ⟨max D₁ D₂, hD₁.trans_le (le_max_left _ _), fun M hM hD floor => ?_⟩
  obtain ⟨C, hC, hFloor, compile⟩ := compile M hM ((le_max_left _ _).trans hD) floor
  refine ⟨C, hC, hFloor, ?_⟩
  intro guard hGuard
  obtain ⟨pad, min₁, hPad, hMin₁, compile⟩ := compile guard hGuard
  obtain ⟨min₂, _, update⟩ := update M hM ((le_max_right _ _).trans hD)
  obtain ⟨offset, H, hOffset, hH, hHlarge, hTiming⟩ := exists_parallelArrayMovie_height M pad
  have hRange : offset + (M : ℕ) ≤ H := by
    have h := (hTiming ((M : ℕ) - 1) (by have := M.pos; omega)).2.1
    have := M.pos
    omega
  let minimum := max min₁ min₂
  refine ⟨minimum, H, hMin₁.trans_le (le_max_left _ _), by have := M.pos; omega, hH, ?_⟩
  intro scale hs hScale count
  obtain ⟨exportBound, compile⟩ := compile scale ((le_max_left _ _).trans hs) hScale count
  refine ⟨exportBound, ?_⟩
  intro space
  obtain ⟨gap₁, room₁, compile⟩ := compile space
  obtain ⟨gap₂, room₂, update⟩ := update scale ((le_max_right _ _).trans hs) count
  let gap := max (max gap₁ gap₂) space
  let room := max room₁ room₂
  refine ⟨gap, room, ?_⟩
  intro ι I t a B width start mid key T row col hMid hMidLarge hCount hWidth hWP hRoom hWide hPeriod hDimensions hAtoms
    hMargin hSep hBalance
  let startLate := start + ((H + mid : ℕ) : ℤ)
  let residue (p : ι) := ((t p).after movie).height % (M : ℕ)
  let mirror (p : ι) := { a p with height := H - residue p }
  let earlyMode := parallelArrayStripMode M (offset + ·)
  let lateMode := parallelArrayStripMode M (fun r => H - (offset + r))
  let earlyLabel (p : ι) := (t p).birthRow M
  let lateLabel (p : ι) := (t p).deathColumn M movie
  have hGap₁ : (gap₁ : ℤ) ≤ gap := Int.ofNat_le.mpr ((le_max_left gap₁ gap₂).trans (le_max_left _ _))
  have hGap₂ : (gap₂ : ℤ) ≤ gap := Int.ofNat_le.mpr ((le_max_right gap₁ gap₂).trans (le_max_left _ _))
  have hGapSpace : (space : ℤ) ≤ gap := Int.ofNat_le.mpr (le_max_right _ _)
  have hRoom₁ : (room₁ : ℤ) ≤ room := Int.ofNat_le.mpr (le_max_left _ _)
  have hRoom₂ : (room₂ : ℤ) ≤ room := Int.ofNat_le.mpr (le_max_right _ _)
  have hScalePos : 0 < scale := (hMin₁.trans_le (le_max_left _ _)).trans_le hs
  have hDis : (I : Set ι).PairwiseDisjoint (fun p => (arrayFootprint movie (a p) scale).finsetCells) :=
    fun {_} hp {_} hq h => (hSep hp hq h).disjoint_finsetCells (Int.natCast_nonneg _)
  have hInj : Set.InjOn key (I : Set ι) := ArrayBoundary.arrayCarrier_injOn I a hScalePos hDis
  have hStrip (axis : Fin 3) (q : Fin ((M : ℕ) + 1)) (j : Fin 3) :
      (room₁ : ℤ) ≤ (arrayGridStrip B axis width q.val).upper j - (arrayGridStrip B axis width q.val).lower j := by
    rw [arrayGridStrip_width]
    split
    · exact hRoom₁.trans (Int.ofNat_le.mpr hWide)
    · exact hRoom₁.trans (hRoom j)
  have hSepFloor (g : ℕ) (hg : (g : ℤ) ≤ gap) :
      ((I : Set ι).Pairwise fun p q => (arrayFootprint movie (a p) scale).SeparatedBy
        (arrayFootprint movie (a q) scale) (g : ℤ)) := by
    intro p hp q hq h
    obtain ⟨j, hj⟩ := hSep hp hq h
    exact ⟨j, hj.imp (fun h => by omega) (fun h => by omega)⟩
  have hLocalMargin (p : ι) (hp : p ∈ I) (j : Fin 3) (C : HalfOpenLatticeBox 3)
      (hC : C = row p ∨ C = col p) :
      C.lower j + (gap₁ : ℤ) ≤ (arrayFootprint movie (a p) scale).lower j ∧
      (arrayFootprint movie (a p) scale).upper j + (gap₁ : ℤ) ≤ C.upper j := by
    have h := hMargin p hp j C hC
    omega
  have hRows (r : Fin (M : ℕ)) (hr : 0 < r.val) :=
    ArrayTrack.gridStrips_neutral M movie I t a T rfl (fun p hp => (hAtoms p hp).2.2.1)
      (fun p hp => (hAtoms p hp).2.2.2) hBalance r hr
  have fitMode (literal : ℕ → ℕ) (q : Fin ((M : ℕ) + 1)) (height : ℕ)
      (hh : height ≤ H) (hLiteral : ∀ r < (M : ℕ), literal r ≤ H) :
      (parallelArrayStripMode M literal q).getD height ≤ H := by
    cases q using Fin.cases with
    | zero => simpa only [parallelArrayStripMode_zero, Option.getD_none] using hh
    | succ r =>
      rw [parallelArrayStripMode_succ]
      change (if r.val = 0 then 0 else literal r.val) ≤ H
      split
      · exact Nat.zero_le _
      · exact hLiteral _ r.isLt
  have earlyFit (p : ι) (hp : p ∈ I) : (earlyMode (earlyLabel p)).getD (a p).height ≤ H := by
    have ht := (hAtoms p hp).2.2.1
    have he := (hAtoms p hp).2.1
    apply fitMode (offset + ·) _ _ (by have := M.pos; omega)
    intro r hr
    have h := (hTiming r hr).2.1
    omega
  have lateFit (p : ι) (_ : p ∈ I) : (lateMode (lateLabel p)).getD (mirror p).height ≤ H :=
    fitMode (fun r => H - (offset + r)) _ _ (Nat.sub_le _ _) (fun _ _ => Nat.sub_le _ _)
  have earlyNeutral (q : Fin ((M : ℕ) + 1)) (k : ℕ)
      (hm : earlyMode q = some k) (hk : 0 < k) : pad ≤ k ∧ k + pad ≤ H ∧
      (∑ p ∈ I with earlyLabel p = q, footprintCharge M movie (a p)) = 0 := by
    cases q using Fin.cases with
    | zero => simp [earlyMode, parallelArrayStripMode_zero] at hm
    | succ r =>
      change parallelArrayStripMode M (offset + ·) r.succ = some k at hm
      rw [parallelArrayStripMode_succ] at hm
      by_cases hr : r.val = 0
      · rw [if_pos hr] at hm
        have := Option.some.inj hm
        omega
      · rw [if_neg hr] at hm
        have hEq := Option.some.inj hm
        rw [← hEq]
        exact ⟨(hTiming _ r.isLt).1, (hTiming _ r.isLt).2.1, (hRows r (Nat.pos_of_ne_zero hr)).1⟩
  have lateNeutral (q : Fin ((M : ℕ) + 1)) (k : ℕ)
      (hm : lateMode q = some k) (hk : 0 < k) : pad ≤ k ∧ k + pad ≤ H ∧
      (∑ p ∈ I with lateLabel p = q, footprintCharge M movie (mirror p)) = 0 := by
    cases q using Fin.cases with
    | zero => simp [lateMode, parallelArrayStripMode_zero] at hm
    | succ r =>
      change parallelArrayStripMode M (fun j => H - (offset + j)) r.succ = some k at hm
      rw [parallelArrayStripMode_succ] at hm
      by_cases hr : r.val = 0
      · rw [if_pos hr] at hm
        have := Option.some.inj hm
        omega
      · rw [if_neg hr] at hm
        have hEq := Option.some.inj hm
        have hL := (hTiming _ r.isLt).1
        have hU := (hTiming _ r.isLt).2.1
        exact ⟨by omega, by omega, (hRows r (Nat.pos_of_ne_zero hr)).2⟩
  obtain ⟨L, A, forward, hL, hA, hLRead, hARead, hEarly, hFProtected⟩ :=
    compile I a B 0 width _ earlyLabel earlyMode start H hCount hWidth hWP (hDimensions 0 (by decide))
      hPeriod (hStrip 0) hH earlyFit (fun p hp j => hLocalMargin p hp j _ (Or.inl rfl))
      (hSepFloor gap₁ hGap₁) earlyNeutral hInj
  obtain ⟨R, B', backward, hR, hB', hRRead, hBRead, hLate, hGProtected⟩ :=
    compile I mirror B 1 width _ lateLabel lateMode startLate H hCount hWidth hWP (hDimensions 1 (by decide))
      hPeriod (hStrip 1) hH lateFit (fun p hp j => hLocalMargin p hp j _ (Or.inr rfl))
      (hSepFloor gap₁ hGap₁) lateNeutral hInj
  dsimp only [Atom.carrier] at hL hA hLRead hARead hR hB' hRRead hBRead
  let selected := (I.filter fun p => (t p).kind = .update).image key
  obtain ⟨U, hU, hV, hUpdateRead, hTracks⟩ := exists_literalArrayTrackUpdateBoundary I t a hScalePos hDis
    (fun p hp => ⟨(hAtoms p hp).1, (hAtoms p hp).2.1⟩)
  let V := U.upwardBy (ArrayBoundary.incrementSelected (movie := movie) selected)
  have hMarginB (g : ℕ) (hg : (g : ℤ) ≤ gap) (p : ι) (hp : p ∈ I) (j : Fin 3) :
      B.lower j + (g : ℤ) ≤ (arrayFootprint movie (a p) scale).lower j ∧
      (arrayFootprint movie (a p) scale).upper j + (g : ℤ) ≤ B.upper j := by
    have h := hMargin p hp j (row p) (Or.inl rfl)
    by_cases hj : j = 0
    · subst j
      have hLow := mul_nonneg (Int.natCast_nonneg ((earlyLabel p).val)) (Int.natCast_nonneg width)
      have hIndex : (((earlyLabel p).val : ℕ) : ℤ) + 1 ≤ (((M : ℕ) + 1 : ℕ) : ℤ) := by
        have := (earlyLabel p).isLt
        omega
      have hUp := mul_le_mul_of_nonneg_right hIndex (Int.natCast_nonneg width)
      change (arrayGridStrip B 0 width (earlyLabel p).val).lower 0 + (gap : ℤ) ≤
        (arrayFootprint movie (a p) scale).lower 0 ∧
        (arrayFootprint movie (a p) scale).upper 0 + (gap : ℤ) ≤
        (arrayGridStrip B 0 width (earlyLabel p).val).upper 0 at h
      rw [arrayGridStrip_lower, arrayGridStrip_upper] at h
      have hB := hDimensions 0 (by decide)
      omega
    · simp only [row, arrayGridStrip, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] at h
      omega
  have hMiddleMargin (g : ℕ) (hg : (g : ℤ) ≤ gap) (p : ArrayCarrier P) (hp : p ∈ U.carriers) (j : Fin 3) :
      B.lower j + (g : ℤ) ≤ (arrayFootprint movie (U.atom p) scale).lower j ∧
      (arrayFootprint movie (U.atom p) scale).upper j + (g : ℤ) ≤ B.upper j := by
    obtain ⟨q, hq, he⟩ := hTracks p hp
    rw [he]
    exact hMarginB g hg q hq j
  have hMiddleSep (g : ℕ) (hg : (g : ℤ) ≤ gap) : (U.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (U.atom p) scale).SeparatedBy
        (arrayFootprint movie (U.atom q) scale) (g : ℤ) := by
    intro p hp q hq hne
    obtain ⟨s, hs, hS⟩ := hTracks p hp
    obtain ⟨t, ht, hT⟩ := hTracks q hq
    have hst : s ≠ t := by
      intro h
      subst t
      have he := hS.trans hT.symm
      exact hne (Prod.ext (congrArg Atom.tile he) (congrArg Atom.anchor he))
    change (arrayFootprint movie (U.atom p) scale).SeparatedBy (arrayFootprint movie (U.atom q) scale) _ 
    rw [hS, hT]
    exact hSepFloor g hg hs ht hst
  have hMiddleHeight (p : ArrayCarrier P) (hp : p ∈ U.carriers) : U.height p < (M : ℕ) := by
    obtain ⟨q, hq, he⟩ := hTracks p hp
    exact ((congrArg Atom.height he).trans (hAtoms q hq).2.1).trans_lt (hAtoms q hq).2.2.1
  have hMiddle : PositiveArrayStage B.finsetCells U V ∅ (start + (H : ℤ)) mid :=
    update B U selected _ mid (fun j => hRoom₂.trans (hRoom j)) hPeriod
      (hU.symm ▸ (Finset.card_image_le.trans hCount)) (hMiddleMargin gap₂ hGap₂) (hMiddleSep gap₂ hGap₂) hMid (hHlarge.trans hMidLarge) hMiddleHeight
  let F := forward
  let G₀ := backward
  let c := startLate + startLate + (H : ℤ)
  let G := reflectRegion movie c G₀
  obtain ⟨leftJoin, rightJoin⟩ := literalTrackMovie_phaseJoins I t key M offset H
    hOffset hH hRange hA hU hV hB'
    (fun p hp => (hAtoms p hp).2.2.1)
    (fun p hp => (congrArg Atom.height (hUpdateRead p hp).1).trans (hAtoms p hp).2.1)
    (fun p hp => (hUpdateRead p hp).2)
    (fun p hp => by rw [hARead p hp, (hAtoms p hp).2.1])
    (fun p hp => hBRead p hp)
  let parts : ParallelArrayMovieParts M B.finsetCells L
      ((R.timeReverse H).shiftHeight (H + mid)) F G start H mid := {
    afterBirth := A
    middleInput := U
    updated := selected
    beforeDeath := B'.timeReverse H
    afterDeath := R.timeReverse H
    birthStage := hEarly
    deathStage := hLate.timeReverse
    birthJoin := leftJoin
    deathJoin := rightJoin
    ordinaryMiddle := hMiddle
    output_eq := rfl }
  have hJoined := parts.positive (fun W hW => hM W hW movie) hH hMid
  have onlyZero (literal : ℕ → ℕ) (q : Fin ((M : ℕ) + 1)) :
      parallelArrayStripMode M literal q = none ↔ q = 0 := by
    cases q using Fin.cases with
    | zero => simp [parallelArrayStripMode_zero]
    | succ r => simp [parallelArrayStripMode_succ, Fin.succ_ne_zero]
  have hi (p : ι) : earlyMode (earlyLabel p) = none ↔ (t p).kind = .input :=
    (onlyZero _ _).trans ((t p).birthRow_eq_zero_iff M)
  have ho (p : ι) : lateMode (lateLabel p) = none ↔ (t p).kind = .output :=
    (onlyZero _ _).trans ((t p).deathColumn_eq_zero_iff M movie)
  have hKeyL : L.carriers = (I.filter fun p => (t p).kind = .input).image key := by
    rw [hL]
    congr 1
    ext p
    simp [hi]
  have hKeyR : R.carriers = (I.filter fun p => (t p).kind = .output).image key := by
    rw [hR]
    congr 1
    ext p
    simp [ho]
  refine ⟨L, (R.timeReverse H).shiftHeight (H + mid), F, G, hKeyL, hKeyR, ?_, ?_, hJoined, parts,
    hU.symm ▸ (Finset.card_image_le.trans hCount),
    (fun p hp => ⟨hMiddleHeight p hp, hMiddleMargin space hGapSpace p hp⟩),
    hMiddleSep space hGapSpace, ?_, ?_, ?_, ?_⟩
  · intro p hp hin
    exact (hLRead p hp ((hi p).mpr hin)).trans (hAtoms p hp).2.1
  · intro p hp hout
    have hKey : key p ∈ R.carriers := by
      rw [hKeyR]
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, hout⟩)
    change (H + mid) + (R.timeReverse H).height (key p) = (H + mid) + residue p
    rw [R.timeReverse_height_of_mem H hKey, hRRead p hp ((ho p).mpr hout)]
    change (H + mid) + (H - (H - residue p)) = _
    have hr : residue p < (M : ℕ) := Nat.mod_lt _ M.pos
    rw [Nat.sub_sub_self (by omega)]

  · obtain ⟨S, _⟩ := hFProtected
    exact S.mapped_literal_charge_zero
  · obtain ⟨S, _⟩ := hGProtected
    exact (S.reflect c).mapped_literal_charge_zero
  · obtain ⟨S, hw, hs, hc⟩ := hFProtected
    refine ⟨S, hw, hs, ?_⟩
    intro p q hq
    obtain ⟨t, ht, he⟩ := hTracks q hq
    change (S.footprint p).SeparatedBy (arrayFootprint movie (U.atom q) scale) (space : ℤ)
    rw [he]
    exact hc p t ht
  · obtain ⟨S, hWidths, hSepPorts, hClear⟩ := hGProtected
    have hFace : c - (startLate + (H : ℤ)) = startLate := by dsimp only [c]; ring
    have hp := S.reflect_protected_widths c guard hWidths hSepPorts
    have hResult : ∃ R : LiteralMoviePorts M movie (c - (startLate + (H : ℤ))) (C + (M : ℕ))
        (((M : ℕ) + 1) * exportBound) false (reflectRegion movie c G₀),
        (∀ j k, k ≠ R.normal j → (C : ℤ) ≤ (R.box j).upper k - (R.box j).lower k ∧
          (R.box j).upper k - (R.box j).lower k < (C : ℤ) + (M : ℤ)) ∧
        Pairwise (fun j k => (projectedLatticeBox (R.box j) movie).SeparatedBy
          (projectedLatticeBox (R.box k) movie) guard) ∧
        (∀ p q, q ∈ U.carriers → (R.footprint p).SeparatedBy (arrayFootprint movie (U.atom q) scale) (space : ℤ)) := by
      refine ⟨S.reflect c, hp.1, hp.2, ?_⟩
      intro p q hq
      rw [S.reflect_footprint]
      obtain ⟨t, ht, he⟩ := hTracks q hq
      rw [he]
      exact hClear p t ht
    rw [hFace] at hResult
    simpa only [Fintype.card_fin, G, G₀, startLate] using hResult





end ContinuousRectangleTilings.ProjectedArray

end

theorem solution : type_of% @ContinuousRectangleTilings.ProjectedArray.exists_guardedParallelArrayMoviePartsOnGrid_countFirst_four_p2mProof_37bf9453ae1f := @ContinuousRectangleTilings.ProjectedArray.exists_guardedParallelArrayMoviePartsOnGrid_countFirst_four_p2mProof_37bf9453ae1f
