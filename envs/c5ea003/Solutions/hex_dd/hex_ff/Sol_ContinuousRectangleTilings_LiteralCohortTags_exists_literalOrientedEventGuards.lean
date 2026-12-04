-- Prove2me | solution 1 for ContinuousRectangleTilings.LiteralCohortTags.exists_literalOrientedEventGuards
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T11:50:00.07849+00:00
-- url     : https://prove2.me/submissions/5a8957d2-da0a-487e-bcf2-f6e92f40a687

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_05.hex_50.Def_RectangleTilingsProtectedLeadPlacement
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_ea.hex_de.Def_RectangleTilingsPhasedStationaryEnclosure
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_2a.hex_cc.Def_RectangleTilingsCoarseCombCutReadback
import Definitions.hex_85.hex_da.Def_RectangleTilingsWideNativeLeadTube
import Definitions.hex_ee.hex_49.Def_RectangleTilingsPhysicalNetworkAxes
import Definitions.hex_fb.hex_af.Def_RectangleTilingsNativeLeadGuards
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_44.hex_de.Def_RectangleTilingsPhysicalArrayUpdates
import Definitions.hex_b4.hex_7b.Def_RectangleTilingsLiteralArrayTracks
import Definitions.hex_9e.hex_be.Def_RectangleTilingsPositiveMovieSlices
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_02.hex_0f.Def_RectangleTilingsTwoSidedCohortAtlas
import Definitions.hex_2f.hex_62.Def_RectangleTilingsRegularLeadCohortCore
import Definitions.hex_6a.hex_09.Def_RectangleTilingsHeterogeneousReceiverSites
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_6d.hex_ab.Def_RectangleTilingsEndpointNetworkExterior
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_ff.hex_51.Def_RectangleTilingsProjectedCornerTubeClearance
import Definitions.hex_a4.hex_11.Def_RectangleTilingsActualCohortCombFamily
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_c0.hex_28.Def_RectangleTilingsSemigroup
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_d7.hex_97.Def_RectangleTilingsNativeTrackPositiveExterior
import Definitions.hex_22.hex_c7.Def_RectangleTilingsCohortLayoutFamily
import Definitions.hex_a3.hex_d6.Def_RectangleTilingsStartingStreamEnclosure
import Definitions.hex_f3.hex_35.Def_RectangleTilingsProjectedWindowOutlet
import Definitions.hex_8d.hex_c4.Def_RectangleTilingsNativePathChart
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_5d.hex_09.Def_RectangleTilingsStationaryEnclosureAnnuli
import Definitions.hex_88.hex_c6.Def_RectangleTilingsCohortPhysicalOverlay
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_82.hex_5d.Def_RectangleTilingsStartingCollarFamilyCharge
import Definitions.hex_28.hex_7b.Def_RectangleTilingsStartingCutPartition
import Definitions.hex_46.hex_0f.Def_RectangleTilingsTwoSidedCohortCore
import Definitions.hex_8b.hex_93.Def_RectangleTilingsStartingCollarStage
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_0a.hex_fa.Def_RectangleTilingsStartingNativeOwnerNode
import Definitions.hex_35.hex_ef.Def_RectangleTilingsNativePathContacts
import Definitions.hex_e6.hex_50.Def_RectangleTilingsNativeCoreDeliveryChart
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_a4.hex_6e.Def_RectangleTilingsLiteralStageLimits
import Definitions.hex_fc.hex_f1.Def_RectangleTilingsGuardNeighborhood
import Definitions.hex_b4.hex_25.Def_RectangleTilingsStartingCollarPieceWidths
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_6a.hex_5c.Def_RectangleTilingsLiteralCohortArrayStage
import Definitions.hex_43.hex_cf.Def_RectangleTilingsArrayTimeReversal
import Definitions.hex_85.hex_cb.Def_RectangleTilingsGroupedArrayConverters
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_17.hex_08.Def_RectangleTilingsNativeMixedCombRegistry
import Definitions.hex_b3.hex_e2.Def_RectangleTilingsTwoSidedCohortComb
import Definitions.hex_2b.hex_94.Def_RectangleTilingsTwoSidedCohortGrid
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_c2.hex_f4.Def_RectangleTilingsPrivateCohortComb
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_dc.hex_5d.Def_RectangleTilingsActualEventGuardInventory
import Theorems.hex_6a.hex_97.Thm_ContinuousRectangleTilings_exists_orientedActualPaddedWideGuards_with_length_bounds

/-! Uniformly fill literal event-free slabs of an actual directional problem. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

open BoundedHoleSchedule



theorem DirectionalHoleAdmissible.projected_width_bound {ambient B : HalfOpenLatticeBox 4}
    {movie : Fin 4} {M g₀ B₀ G : ℕ} {kind : DirectionalHoleKind movie}
    (h : DirectionalHoleAdmissible ambient B movie M g₀ B₀ G kind)
    (hKind : kind.isBaseRun = false) (j : Fin 3) :
    (projectedLatticeBox B movie).upper j - (projectedLatticeBox B movie).lower j ≤ (B₀ : ℤ) := by
  cases kind with
  | bounded => exact h.side_condition (movie.succAbove j)
  | movieLong => exact h.side_condition (movie.succAbove j) (Fin.succAbove_ne _ _)
  | baseRun => cases hKind





end ContinuousRectangleTilings

end

/-! Private terminal columns for bounded vertically stacked F/G neighborhoods. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton
open ProjectedArray



theorem blockedCohortMeshLabels_card_le {ι : Type*} (S : Finset ι) (B : ι → HalfOpenLatticeBox 3)
    (T width : ℕ) (axis : Fin 3) (hWidth : ∀ t ∈ S, (B t).upper axis - (B t).lower axis ≤ (width : ℤ)) :
    (blockedCohortMeshLabels S B T axis).card ≤ S.card * width := by
  calc
    _ ≤ ∑ t ∈ S, ((Finset.Ico ((B t).lower axis) ((B t).upper axis)).image (· / gridPitch T)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ S, width := by
      apply Finset.sum_le_sum
      intro t ht
      refine Finset.card_image_le.trans ?_
      rw [Int.card_Ico]
      exact Int.toNat_le.mpr (hWidth t ht)
    _ = _ := by simp







namespace PrivateCohortComb

variable {n : ℕ} (W : PrivateCohortComb n)



end PrivateCohortComb









namespace StackedPhysicalExit

variable {T minSpan extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
  {reverse : Fin 3 → Bool} {axis : Fin 3}



















end StackedPhysicalExit











end ContinuousRectangleTilings

end

/-! Allocate late native lead endpoints around all literal stationary obstacles. -/
set_option autoImplicit false
set_option maxHeartbeats 4300000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton



theorem stationaryLeadBans_card {ρ : Type} (S : Finset ρ) (R : ρ → HalfOpenLatticeBox 3)
    (long : ρ → Fin 3) (T bound : ℕ)
    (hShort : ∀ r ∈ S, ∀ j ≠ long r, (R r).upper j - (R r).lower j ≤ (bound : ℤ)) (j : Fin 3) :
    (stationaryLeadBans S R long T j).card ≤ S.card * bound := by
  classical
  by_cases hj : j = 0
  · simp only [stationaryLeadBans, if_pos hj]
    apply (blockedCohortMeshLabels_card_le _ R T bound 0 ?_).trans
      (Nat.mul_le_mul_right _ (Finset.card_filter_le _ _))
    intro r hr
    obtain ⟨hr, hl⟩ := Finset.mem_filter.mp hr
    exact hShort r hr 0 (by rw [hl]; decide)
  · by_cases hj' : j = 1
    · simp only [stationaryLeadBans, if_neg hj, if_pos hj']
      apply (blockedCohortMeshLabels_card_le _ R T bound 1 ?_).trans
        (Nat.mul_le_mul_right _ (Finset.card_filter_le _ _))
      intro r hr
      obtain ⟨hr, hl⟩ := Finset.mem_filter.mp hr
      exact hShort r hr 1 (Ne.symm hl)
    · simp [stationaryLeadBans, hj, hj']





end ContinuousRectangleTilings

end

/-! Read the literal original footprint and periodic carrier from each actual native enclosure. -/
set_option autoImplicit false
set_option maxHeartbeats 4400000
noncomputable section

namespace ContinuousRectangleTilings

open LiteralCohortTags



/-- All of the physical carrier fits the actual inner native node.
The two grown base coordinates use the literal selected M-lengths. -/
theorem openCornerCarrier_nested_nativeNode
    (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) (lo hi : Site 3)
    (hFL : ∀ j, f j ≤ L j) (hLo : ∀ j, lo j ≤ 0)
    (hHi : ∀ j, (openCornerReach f L j : ℤ) ≤ hi j) :
    (openCornerArenas a s f L).carrier.IsNestedIn (openCornerBox a s lo hi) := by
  intro j
  have h₁ := hLo j
  have h₂ := hHi j
  have h₃ := hFL j
  fin_cases j
  · cases hs : s 0 <;>
      simp [openCornerArenas, openCornerRect, openCornerBox, openCornerReach, hs] at h₁ h₂ h₃ ⊢ <;> omega
  · cases hs : s 1 <;>
      simp [openCornerArenas, openCornerRect, openCornerBox, openCornerReach, hs] at h₁ h₂ h₃ ⊢ <;> omega
  · cases hs : s 2 <;>
      simp [openCornerArenas, openCornerRect, openCornerBox, openCornerReach, hs] at h₁ h₂ h₃ ⊢ <;> omega



end ContinuousRectangleTilings

end

/-! Bound the real receiver registry before allocating its final lead rays. -/
set_option autoImplicit false
set_option maxHeartbeats 5300000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton



/-- A coarse stationary ban is represented by its exact fine label
when choosing the native departure. This does not increase its count. -/
theorem wideNativeStationaryBans_compatible {ρ : Type} (O : Finset ρ)
    (B : ρ → HalfOpenLatticeBox 3) (long : ρ → Fin 3) (T enlargement bound : ℕ)
    (hShort : ∀ r ∈ O, ∀ j ≠ long r, (B r).upper j - (B r).lower j ≤ (bound : ℤ)) :
    let mesh := wideNativeGridScale T enlargement
    let blocked (j : Fin 3) := (stationaryLeadBans O B long mesh j).image (wideNativeFineLabel enlargement)
    (∀ j, (blocked j).card ≤ O.card * bound) ∧
    ∀ (j : Fin 3) (q p : ℤ), p = wideNativeFineLabel enlargement q → p ∉ blocked j →
      q ∉ stationaryLeadBans O B long mesh j := by
  classical
  intro mesh blocked
  constructor
  · intro j
    refine (Finset.card_image_le (f := wideNativeFineLabel enlargement)).trans ?_
    exact stationaryLeadBans_card O B long mesh bound hShort j
  · intro j q p hp hn hq
    exact hn (Finset.mem_image.mpr ⟨q, hq, hp.symm⟩)



end ContinuousRectangleTilings

end

/-! The guarded native covers retain their exact original scheduled footprints. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section

namespace ContinuousRectangleTilings

/-- The original periodic carrier is contained in the actual guard
chosen in either orientation from its physical raw rectangle. -/
theorem openCornerCarrier_nested_in_paddedGuard
    (F G : HalfOpenLatticeBox 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (hL : ∀ j, f j ≤ L j)
    (hLo : ∀ j, openCornerAmbientLo (openCornerAnchor F s) s G j ≤ 0)
    (hHi : ∀ j, (openCornerReach f L j : ℤ) ≤ openCornerAmbientHi (openCornerAnchor F s) s G j) :
    (openCornerArenas (openCornerAnchor F s) s f L).carrier.IsNestedIn G := by
  have hbox : openCornerBox (openCornerAnchor F s) s
      (openCornerAmbientLo (openCornerAnchor F s) s G)
      (openCornerAmbientHi (openCornerAnchor F s) s G) = G := by
    apply HalfOpenLatticeBox.ext <;> funext j <;> cases h : s j <;>
      simp [openCornerBox, openCornerAmbientLo, openCornerAmbientHi, h]
  rw [← hbox]
  exact openCornerCarrier_nested_nativeNode (openCornerAnchor F s) s f L _ _ hL hLo hHi

namespace LiteralCohortTags



end LiteralCohortTags

end ContinuousRectangleTilings

end

/-! Select and read back the native guards of the original scheduled subband. -/
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 17000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open RectilinearNetworkSkeleton

/-- The original physically separated holes determine the actual
local carriers and every native exit for either orientation. The
stationary registry is included before any of their labels are chosen. -/
theorem exists_literalOrientedEventGuards_p2mProof_1ce5de1be7ba {ι σ : Type} [DecidableEq ι] [Fintype σ]
    (M : ℕ+) (T pad fat enlargement countBound width stationaryWidth : ℕ)
    (wallReserve collarReserve landingDepth outerDepth : ℕ)
    (hFat : 0 < fat) (hFT : fat ≤ T) (hPad : fat ≤ pad) (hReserve : wallReserve < fat)
    (A : HalfOpenLatticeBox 4) (original : ι → HalfOpenLatticeBox 4) (I : Finset ι)
    (movie : Fin 4) (kind : ι → DirectionalHoleKind movie) (band : EventInterval) (reverse : Bool)
    (minimum clearance : ℕ) (stationaryBoxes : σ → HalfOpenLatticeBox 3)
    (stationaryActual : σ → Finset (Site 3)) (long : σ → Fin 3) :
    let mesh := wideNativeGridScale T enlargement
    let wing := wideNativeGridWing T enlargement
    let extCount := Fintype.card σ * stationaryWidth
    let banBound := countBound * width + extCount
    let extra := paddedWideLandingBudget T enlargement fat (2 * countBound) banBound
    let travel := extra + 4 * T + landingDepth
    let near := fat + mesh
    let margin := max fat collarReserve
    let radius := 2 * width + margin + (M : ℕ) + travel + fat + mesh + outerDepth + near
    let growth := (radius : ℤ) + 2 * (mesh : ℤ)
    let B := projectedLatticeBox A movie
    let S := regularPhysicalMovieBandInventory I original movie kind band
    let V := ↥S
    let F (p : V) := projectedLatticeBox (original p.val) movie
    let f (p : V) (j : Fin 3) := ((F p).upper j - (F p).lower j).toNat
    let len (p : ι) := ((original p).upper movie - (original p).lower movie).toNat
    let level (p : ι) := if reverse then (band.lower + band.upper) - ((original p).lower movie + (len p : ℤ))
      else (original p).lower movie
    let slots := Slot S level len band.lower band.upper
    let own := eventOwner S level len band.lower band.upper
    let axis := LiteralCohortTags.axis S level len band.lower band.upper
    let statHalo (p : σ) := paletteHalo (stationaryBoxes p) 1
    let blocked (j : Fin 3) :=
      (stationaryLeadBans (Finset.univ : Finset σ) statHalo long mesh j).image (wideNativeFineLabel enlargement)
    let banned (j : Fin 3) := blockedCohortMeshLabels (Finset.univ : Finset V) F T j ∪ blocked j
    (∀ p j, j ≠ long p → (statHalo p).upper j - (statHalo p).lower j ≤ (stationaryWidth : ℤ)) →
    I.card ≤ countBound → 14 * T + 3 * pad ≤ minimum →
    2 * (radius + 2 * mesh) + 1 ≤ clearance → radius + 4 * mesh ≤ clearance →
    band.upper - band.lower ≤ (clearance : ℤ) →
    (∀ j ≠ movie, 2 * ((radius : ℤ) + 2 * mesh) + 1 ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (original p) movie M minimum width clearance (kind p)) →
    ((I : Set ι).Pairwise fun p q => (original p).SeparatedBy (original q) (clearance : ℤ)) →
    (∀ p, stationaryActual p ⊆ (stationaryBoxes p).finsetCells) →
    (∀ p, (stationaryBoxes p).IsNestedIn B) →
    (∀ v p, (F v).SeparatedBy (stationaryBoxes p) (growth + 1)) →
    ∃ (L : V → Fin 3 → ℕ) (side : V → Fin 3 → Bool) (G : V → HalfOpenLatticeBox 3),
    let anchor (v : V) := openCornerAnchor (F v) (side v)
    let cut (t : slots) := ((openCornerReach (f (own t)) (L (own t)) (openCornerTurnAxis (axis t)) + fat + wing : ℕ) : ℤ)
    let carrier (v : V) := (openCornerArenas (anchor v) (side v) (f v) (L v)).carrier
    let station := Finset.univ.biUnion stationaryActual
    (∀ v j, (M : ℕ) ∣ L v j ∧ f v j + fat ≤ L v j ∧ f v j + collarReserve ≤ L v j ∧ L v j < f v j + margin + M) ∧
    (∀ v j, fat ≤ f v j ∧ f v j ≤ width) ∧
    (∀ v, (F v).IsNestedIn (G v) ∧ (G v).IsNestedIn B) ∧
    (∀ v j, IsCoarseAtlasCut B 0 mesh fat j ((G v).lower j) ∧ IsCoarseAtlasCut B 0 mesh fat j ((G v).upper j)) ∧
    (∀ v j, (openCornerAmbientLo (anchor v) (side v) (G v) j = 0 ∧ openCornerAmbientLo (anchor v) (side v) B j = 0) ∨
      openCornerAmbientLo (anchor v) (side v) (G v) j ≤ -(fat : ℤ) - (mesh : ℤ)) ∧
    (∀ v j, ((openCornerReach (f v) (L v) j + travel + fat + mesh + (if j = 2 then outerDepth else 0) : ℕ) : ℤ) ≤
      openCornerAmbientHi (anchor v) (side v) (G v) j) ∧
    (∀ v j, if side v j then B.lower j + (fat : ℤ) ≤ (G v).lower j else (G v).upper j + (fat : ℤ) ≤ B.upper j) ∧
    (∀ v j, (if side v j then (G v).upper j = B.upper j else (G v).lower j = B.lower j) →
      openCornerAmbientLo (anchor v) (side v) (G v) j = 0) ∧
    (∀ v j, (F v).lower j - (G v).lower j ≤ growth ∧ (G v).upper j - (F v).upper j ≤ growth) ∧
    (Pairwise fun v w => (G v).SeparatedBy (G w) 1) ∧
    (∀ v p, (G v).SeparatedBy (stationaryBoxes p) 1) ∧
    (∀ v, (carrier v).IsNestedIn (G v)) ∧
    (Pairwise fun v w => Disjoint (carrier v).finsetCells (carrier w).finsetCells) ∧
    (∀ v, (carrier v).finsetCells ⊆ B.finsetCells ∧ Disjoint (carrier v).finsetCells station) ∧
    station ⊆ B.finsetCells ∧
    (∀ t, (wallReserve : ℤ) < cut t) ∧
    let J := Fin ((banBound + Fintype.card slots + 1) * (8 * enlargement + 1) + Fintype.card slots)
    ∃ (X : ∀ t, FixedApertureBentExit J banned T pad (wing + fat) fat extra
        (F (own t)) (f (own t)) (L (own t)) (side (own t)) (axis t) (cut t))
      (coarse : slots → Site 3),
      (∀ t j, j ≠ (2 : Fin 3) → (X t).far j = wideNativeFineLabel enlargement (coarse t j) ∧
        (X t).far j ∉ banned j ∧ coarse t j ∉ stationaryLeadBans (Finset.univ : Finset σ) statHalo long mesh j) ∧
      (∀ j ≠ (2 : Fin 3), Function.Injective fun t => coarse t j) ∧
      (∀ t, let j := openCornerTurnAxis (axis t)
        (openCornerReach (f (own t)) (L (own t)) j : ℤ) + (fat : ℤ) ≤ cut t ∧
        cut t + ((X t).turn : ℤ) + 3 * (T : ℤ) ≤ (openCornerReach (f (own t)) (L (own t)) j : ℤ) + extra) ∧
      ∀ t j, j ≠ (2 : Fin 3) → let r := (openCornerReach (f (own t)) (L (own t)) j : ℤ)
        let z := if j = axis t then r + ((X t).native.span : ℤ) else cut t + ((X t).turn : ℤ)
        r + (fat : ℤ) + wing ≤ z + (T : ℤ) ∧ z + 2 * (T : ℤ) + wing + fat ≤ r + extra := by
  classical
  intro mesh wing extCount banBound extra travel near margin radius growth B S V F f len level slots own axis statHalo blocked banned
    hStatWidth hCount hOpening hGap hWall hBand hAmbient hGeom hSep hActual hStationIn hStationPair
  obtain ⟨hBlock, hCompatible⟩ :=
    wideNativeStationaryBans_compatible (Finset.univ : Finset σ) statHalo long T enlargement stationaryWidth
      (fun p _ => hStatWidth p)
  obtain ⟨L, side, G, hDvd, hUpper, hNested, hCuts, hNear, hFar, hAway, hCopy, hGrow, hPair,
    X, coarse, hCoarse, hInj, hBend, hCut, hWindow⟩ :=
    exists_orientedActualPaddedWideGuards_with_length_bounds M T pad fat enlargement countBound width extCount
      wallReserve collarReserve landingDepth outerDepth hFat hFT hPad hReserve A original I movie kind band reverse
      minimum clearance blocked hCount hOpening hGap hWall hBand hAmbient hGeom hSep
      (fun j => by simpa [extCount, blocked, mesh] using hBlock j)
  let anchor (v : V) := openCornerAnchor (F v) (side v)
  let carrier (v : V) := (openCornerArenas (anchor v) (side v) (f v) (L v)).carrier
  have hWidth (v : V) (j : Fin 3) : fat ≤ f v j ∧ f v j ≤ width := by
    obtain ⟨⟨hp, _⟩, hk⟩ := (mem_regularPhysicalMovieBandInventory I original movie kind band v.val).mp v.property
    have hMin := (hGeom v.val hp).minimum_width (movie.succAbove j)
    have hMax := (hGeom v.val hp).projected_width_bound hk j
    have hSize : (f v j : ℤ) = (F v).upper j - (F v).lower j :=
      Int.toNat_of_nonneg (sub_nonneg.mpr ((hGeom v.val hp).nested (movie.succAbove j)).2.1)
    change (minimum : ℤ) ≤ (F v).upper j - (F v).lower j at hMin
    change (F v).upper j - (F v).lower j ≤ (width : ℤ) at hMax
    rw [← hSize] at hMin hMax
    exact ⟨(by omega : fat ≤ minimum).trans (Int.ofNat_le.mp hMin), Int.ofNat_le.mp hMax⟩
  have hCar (v : V) : (carrier v).IsNestedIn (G v) := by
    apply openCornerCarrier_nested_in_paddedGuard (F v) (G v) (side v) (f v) (L v)
    · exact fun j => (Nat.le_add_right _ _).trans (hDvd v j).2.1
    · intro j
      rcases hNear v j with h | h
      · exact h.1.le
      · have hf := Int.natCast_nonneg fat
        have hm := Int.natCast_nonneg mesh
        change openCornerAmbientLo (anchor v) (side v) (G v) j ≤ -(fat : ℤ) - mesh at h
        exact h.trans (by omega : -(fat : ℤ) - (mesh : ℤ) ≤ 0)
    · intro j
      have h := hFar v j
      change ((openCornerReach (f v) (L v) j + travel + fat + mesh + (if j = 2 then outerDepth else 0) : ℕ) : ℤ) ≤
        openCornerAmbientHi (openCornerAnchor (F v) (side v)) (side v) (G v) j at h
      exact (Int.ofNat_le.mpr (by omega)).trans h
  let station := Finset.univ.biUnion stationaryActual
  have hGuardStation (v : V) (p : σ) : (G v).SeparatedBy (stationaryBoxes p) 1 := by
    obtain ⟨j, h | h⟩ := hStationPair v p
    · have hh := (hGrow v j).2
      change (G v).upper j - (F v).upper j ≤ growth at hh
      exact ⟨j, Or.inl (by omega)⟩
    · have hh := (hGrow v j).1
      change (F v).lower j - (G v).lower j ≤ growth at hh
      exact ⟨j, Or.inr (by omega)⟩
  have hCarStation (v : V) : Disjoint (carrier v).finsetCells station := by
    apply Finset.disjoint_left.mpr
    intro x hx hStay
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hStay
    exact Finset.disjoint_left.mp ((hGuardStation v p).disjoint_finsetCells (by norm_num)) ((hCar v).finsetCells_subset hx) (hActual p hp)
  refine ⟨L, side, G, fun v j => ⟨(hDvd v j).1, (hDvd v j).2.1, (hDvd v j).2.2, hUpper v j⟩,
    hWidth, hNested, hCuts, hNear, hFar, hAway, hCopy, hGrow, hPair, hGuardStation, hCar, ?_, ?_,
    Finset.biUnion_subset.mpr (fun p _ => (hActual p).trans (hStationIn p).finsetCells_subset), hCut,
    X, coarse, ?_, hInj, ?_, hWindow⟩
  · intro v w he
    exact ((hPair he).disjoint_finsetCells (by norm_num)).mono (hCar v).finsetCells_subset (hCar w).finsetCells_subset
  · intro v
    exact ⟨(hCar v).finsetCells_subset.trans (hNested v).2.finsetCells_subset, hCarStation v⟩
  · intro t j hj
    have h := hCoarse t j hj
    have hn : (X t).far j ∉ blocked j := fun hp => h.2 (Finset.mem_union_right _ hp)
    exact ⟨h.1, h.2, hCompatible j (coarse t j) ((X t).far j) h.1 hn⟩
  · intro t
    refine ⟨?_, hBend t⟩
    have h := Int.natCast_nonneg wing
    change (openCornerReach (f (own t)) (L (own t)) (openCornerTurnAxis (axis t)) : ℤ) + (fat : ℤ) ≤
      ((openCornerReach (f (own t)) (L (own t)) (openCornerTurnAxis (axis t)) + fat + wing : ℕ) : ℤ)
    push_cast
    omega

end ContinuousRectangleTilings.LiteralCohortTags

end

theorem solution : type_of% @ContinuousRectangleTilings.LiteralCohortTags.exists_literalOrientedEventGuards_p2mProof_1ce5de1be7ba := @ContinuousRectangleTilings.LiteralCohortTags.exists_literalOrientedEventGuards_p2mProof_1ce5de1be7ba
