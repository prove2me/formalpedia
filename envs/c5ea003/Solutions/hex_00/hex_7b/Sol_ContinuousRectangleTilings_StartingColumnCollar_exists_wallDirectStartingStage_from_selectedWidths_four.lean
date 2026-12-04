-- Prove2me | solution 1 for ContinuousRectangleTilings.StartingColumnCollar.exists_wallDirectStartingStage_from_selectedWidths_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:31:48.519666+00:00
-- url     : https://prove2.me/submissions/8df15cef-7199-492f-9629-f67b4932f84a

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
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_f8.hex_59.Def_RectangleTilingsWallStartingStage
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_d3.hex_17.Def_RectangleTilingsWallCompiledLiteralCohorts
import Definitions.hex_b4.hex_25.Def_RectangleTilingsStartingCollarPieceWidths
import Definitions.hex_39.hex_e9.Def_RectangleTilingsStartingColumnCollarCore
import Definitions.hex_8b.hex_93.Def_RectangleTilingsStartingCollarStage
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_88.hex_2c.Def_RectangleTilingsLiteralCohortConverter
import Definitions.hex_6a.hex_5c.Def_RectangleTilingsLiteralCohortArrayStage
import Definitions.hex_93.hex_4d.Def_RectangleTilingsFixedWindowExportSelectors
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_ed.hex_4d.Def_RectangleTilingsTwoAxisBands
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_d1.hex_dc.Def_RectangleTilingsStartingCollarProjectedWrapper
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Theorems.hex_5a.hex_d8.Thm_ContinuousRectangleTilings_StartingColumnCollar_exists_wallPositiveUpperCollar_four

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

/-- The actual disjoint network and room cells tile positively below
the literal event, even if different cells use different periodic axes. -/
theorem TwoAxisCondition.exists_networkPrefixCells_threshold_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ {ι : Type} (M : ℕ) (_hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M)
      (i : Fin 4) (cells : Finset ι) (B : ι → HalfOpenLatticeBox 3) (start : ℤ) (front : ℕ),
      C ≤ front → (cells : Set ι).PairwiseDisjoint (fun c => (B c).finsetCells) →
      (∀ c ∈ cells, ∀ j, (C : ℤ) ≤ (B c).upper j - (B c).lower j) →
      (∀ c ∈ cells, ∃ free : Fin 3, ∀ j ≠ free, (M : ℤ) ∣ (B c).upper j - (B c).lower j) →
      FiniteRegionTiling P (extrudedRegion i start front (cells.biUnion fun c => (B c).finsetCells)) := by
  obtain ⟨C, hC, hFill⟩ := hP.exists_networkPrefixPrism_threshold_four
  refine ⟨C, hC, fun M hM i cells B start front hFront hDisj hWide hPeriod => ?_⟩
  rw [extrudedRegion_biUnion]
  apply FiniteRegionTiling.biUnion
  · intro c hc d hd hcd
    exact extrudedRegion_disjoint i start front (hDisj hc hd hcd)
  · intro c hc
    obtain ⟨free, hFree⟩ := hPeriod c hc
    exact hFill M hM i free (B c) start front hFront (hWide c hc free)
      (fun j => sub_nonneg.mp ((Int.natCast_nonneg C).trans (hWide c hc j))) hFree





















end ContinuousRectangleTilings

/-! Periodic base pieces of the actual lower part of a cohort converter. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton ProjectedArray



namespace CohortCoreCover

variable {M width : ℕ} {U : Finset (Site 3)}











theorem exists_originalPrefix_threshold {P : Finset (Box 4)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
      (U : Finset (Site 3)) (_cert : CohortCoreCover M C U) (i : Fin 4) (start : ℤ) (front : ℕ),
      C ≤ front → FiniteRegionTiling P (extrudedRegion i start front U) := by
  obtain ⟨C, hC, fill⟩ := hP.exists_networkPrefixCells_threshold_four
  refine ⟨C, hC, ?_⟩
  intro M hM U cert i start front hf
  rw [← cert.cover]
  exact fill M hM i Finset.univ cert.box start front hf
    (fun _ _ _ _ h => cert.disjoint h) (fun t _ => cert.fat t) (fun t _ => cert.periodic t)

end CohortCoreCover











end ContinuousRectangleTilings

end

/-! Exact two-face collar at a physical column that persists after a starting cut. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings



namespace StartingColumnCollar

variable (C : StartingColumnCollar)

































theorem face_other_width (k : Fin 2) (j : Fin 3) (hx : j ≠ 0) (hn : j ≠ normal k) :
    (C.face k).upper j - (C.face k).lower j = (C.footprintWidth j : ℤ) := by
  fin_cases k <;> fin_cases j <;> simp_all [face, normal, openCornerRect_width, Nat.cast_add]





end StartingColumnCollar
end ContinuousRectangleTilings

end

/-! Compile the two physical starting collars with their real wall bounds intact. -/
set_option autoImplicit false
set_option maxHeartbeats 4900000
noncomputable section

namespace ContinuousRectangleTilings.StartingColumnCollar

open ProjectedArray



/-- The two independent face collars compile as one actual local
certificate. The directly tiled corner remains closed, and the two
real streams retain normal intervals and own-column clearance. -/
theorem exists_wallDirectStartingStage_four {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (width : ℕ) (hWidth : 0 < width) (retile : PrimitiveWindowRetiler P M width) (guard : ℤ) (hGuard : 0 ≤ guard) :
    ∃ lower minimum upper : ℕ, ∃ radius : ℤ, 0 < lower ∧ 0 < minimum ∧ 0 < upper ∧ 0 < radius ∧
      ∀ (C : StartingColumnCollar) (B : HalfOpenLatticeBox 3) (clearance margin : ℤ)
        (movie : Fin 4) (start cut : ℤ) (height scale : ℕ),
      0 ≤ clearance → C.original.carrier.IsNestedIn B → (∀ k, (C.face k).IsNestedIn B) →
      (∀ k, margin ≤ (C.footprintWidth (normal k) : ℤ)) →
      (∀ k, margin ≤ (C.carrierWidth (normal k) : ℤ) - C.footprintWidth (normal k) - C.collarWidth k) →
      (∀ k, 0 < C.collarWidth k ∧ (M : ℕ) ∣ C.collarWidth k) →
      (∀ k, (M : ℕ) ∣ C.extensionWidth k) →
      (∀ k, 2 * (clearance + radius + 1) + (M : ℤ) ≤ (C.extensionWidth k : ℤ)) →
      (∀ j ≠ (0 : Fin 3), 2 * (radius + 1) + (M : ℤ) ≤ (C.footprintWidth j : ℤ)) →
      (∀ j, (minimum : ℤ) ≤ C.corner.upper j - C.corner.lower j) →
      (∀ k j, (lower : ℤ) ≤ (C.extension k).upper j - (C.extension k).lower j) →
      start + (lower : ℤ) ≤ cut → cut + (upper : ℤ) ≤ start + (height : ℤ) →
      ∃ X : LiteralCohortStageCertificate P M movie scale (width + M) 2 start cut height C.directBase C.directInput
        (Fin.elim0 : Fin 0 → Atom P),
        X.streams.count = 2 ∧
        (∀ t j, j ≠ X.streams.normal t → (width : ℤ) ≤ (X.streams.box t).upper j - (X.streams.box t).lower j) ∧
        (∀ t, ∃ k : Fin 2, X.streams.normal t = movie.succAbove (normal k) ∧
          (X.streams.box t).lower (X.streams.normal t) = (C.face k).lower (normal k) ∧
          (X.streams.box t).upper (X.streams.normal t) = (C.face k).upper (normal k) ∧
          B.lower (normal k) + margin ≤ (X.streams.box t).lower (X.streams.normal t) ∧
          (X.streams.box t).upper (X.streams.normal t) + margin ≤ B.upper (normal k)) ∧
        (∀ t, (X.streams.footprint t).SeparatedBy C.original.footprint clearance) ∧
        (Pairwise fun t u => (X.streams.footprint t).SeparatedBy (X.streams.footprint u) guard) ∧
        finiteRegionCharge P X.ports =
          finiteRegionCharge P (literalTailRegion movie cut (start + (height : ℤ)) C.directBase) ∧
        (∀ t, if C.reflected 0 then (X.streams.footprint t).upper 0 + clearance ≤ C.original.footprint.lower 0
          else C.original.footprint.upper 0 + clearance ≤ (X.streams.footprint t).lower 0) ∧
        (∀ t j, movie.succAbove j ≠ X.streams.normal t →
          guard ≤ (X.streams.box t).lower (movie.succAbove j) - B.lower j ∧
          guard ≤ B.upper j - (X.streams.box t).upper (movie.succAbove j)) := by
  obtain ⟨lower, hL, fillLower⟩ := CohortCoreCover.exists_originalPrefix_threshold hP
  obtain ⟨minimum, radius, hMin, hRad, fillUpper⟩ :=
    exists_wallPositiveUpperCollar_four hP M hM width hWidth retile guard hGuard
  let upper := max minimum (2 * width + (M : ℕ))
  refine ⟨lower, minimum, upper, radius, hL, hMin, hMin.trans_le (le_max_left _ _), hRad, ?_⟩
  intro C B clearance margin movie start cut height scale hClear hB hFaceNest hNear hFar hPeriod hExt hFree hFoot hCorner
    hFat hBefore hAfter
  let front := (cut - start).toNat
  let rear := (start + (height : ℤ) - cut).toNat
  have hCut : start ≤ cut ∧ cut ≤ start + (height : ℤ) := by
    have hl := Int.natCast_nonneg lower
    have hu := Int.natCast_nonneg upper
    omega
  have hF : (front : ℤ) = cut - start := Int.toNat_of_nonneg (sub_nonneg.mpr hCut.1)
  have hR : (rear : ℤ) = start + (height : ℤ) - cut := Int.toNat_of_nonneg (sub_nonneg.mpr hCut.2)
  have hFront : lower ≤ front := by omega
  have hRear : upper ≤ rear := by omega
  have ht : cut + (rear : ℤ) = start + (height : ℤ) := by omega
  have hLow : FiniteRegionTiling P (literalPrefixRegion movie start cut C.directCore) :=
    fillLower M hM C.directCore (C.extensionsCoreCover M lower hExt (fun k => (hPeriod k).2) hFat)
      movie start front hFront
  obtain ⟨ports, S, hCount, hWidth', hEnds, hOwn, hApart, hPorts, hPositive, hCharge, hX, hInset⟩ :=
    fillUpper C B clearance margin movie cut rear hClear hB hFaceNest hNear hFar hPeriod hFree hFoot hCorner hRear
  -- Transport the full tuple at once to preserve the stream indices.
  have hFinal : ∃ V : LiteralMoviePorts M movie (start + (height : ℤ)) (width + M) 2 true ports,
      V.count = 2 ∧
      (∀ t j, j ≠ V.normal t → (width : ℤ) ≤ (V.box t).upper j - (V.box t).lower j) ∧
      (∀ t, ∃ k : Fin 2, V.normal t = movie.succAbove (normal k) ∧
        (V.box t).lower (V.normal t) = (C.face k).lower (normal k) ∧
        (V.box t).upper (V.normal t) = (C.face k).upper (normal k) ∧
        B.lower (normal k) + margin ≤ (V.box t).lower (V.normal t) ∧
        (V.box t).upper (V.normal t) + margin ≤ B.upper (normal k)) ∧
      (∀ t, (V.footprint t).SeparatedBy C.original.footprint clearance) ∧
      (Pairwise fun t u => (V.footprint t).SeparatedBy (V.footprint u) guard) ∧
      (∀ t, if C.reflected 0 then (V.footprint t).upper 0 + clearance ≤ C.original.footprint.lower 0
        else C.original.footprint.upper 0 + clearance ≤ (V.footprint t).lower 0) ∧
      (∀ t j, movie.succAbove j ≠ V.normal t →
        guard ≤ (V.box t).lower (movie.succAbove j) - B.lower j ∧
        guard ≤ B.upper j - (V.box t).upper (movie.succAbove j)) := by
    rw [← ht]
    exact ⟨S, hCount, hWidth', hEnds, hOwn, hApart, hX, hInset⟩
  obtain ⟨V, h1, h2, h3, h4, h5, h6, h7⟩ := hFinal
  let X := C.certifyDirectCut (width + M) scale height start cut hCut ports V hPorts hLow hPositive
  exact ⟨X, h1, h2, h3, h4, h5, hCharge, h6, h7⟩

end ContinuousRectangleTilings.StartingColumnCollar

end

/-! A positive direct starting patch from the collar widths selected in the grid. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings.StartingColumnCollar

open ProjectedArray

/-- The width choices used by the projected starting receiver also suffice
for positive original tiles below and above the literal event cut. The
required transverse aperture is chosen early. A later increase in clearance
only increases the two shared extension lengths in the free guard. -/
theorem exists_wallDirectStartingStage_from_selectedWidths_four_p2mProof_6eadd911ebe8 {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (width : ℕ) (hWidth : 0 < width) (retile : PrimitiveWindowRetiler P M width) (guard : ℤ) (hGuard : 0 ≤ guard) :
    ∃ front rear aperture : ℕ, ∃ widthNeed : ℕ → Fin 3 → ℕ, 0 < front ∧ 0 < rear ∧ 0 < aperture ∧
      (∀ clear j, aperture ≤ widthNeed clear j) ∧
      (∀ clear (j : Fin 3), j ≠ 0 → widthNeed clear j = aperture) ∧
      ∀ (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) (w u : Fin 2 → ℕ)
        (B : HalfOpenLatticeBox 3) (clear margin buffer : ℕ)
        (movie : Fin 4) (start cut : ℤ) (height scale : ℕ),
      let C : StartingColumnCollar := ⟨a, s, f, L, w, u⟩
      let widths (j : Fin 3) := (![u 0, w 0, w 1] : Fin 3 → ℕ) j
      C.original.carrier.IsNestedIn B → C.directBase ⊆ B.finsetCells → buffer ≤ margin → u 0 = u 1 →
      (∀ j, max aperture margin ≤ f j) →
      (∀ j, widthNeed clear j ≤ widths j ∧ (M : ℕ) ∣ widths j ∧ f j + widths j + margin ≤ L j) →
      start + (front : ℤ) ≤ cut → cut + (rear : ℤ) ≤ start + (height : ℤ) →
      ∃ X : LiteralCohortStageCertificate P M movie scale (width + M) 2 start cut height C.directBase C.directInput
          (Fin.elim0 : Fin 0 → Atom P),
        X.streams.count = 2 ∧
        (∀ t j, j ≠ X.streams.normal t → (width : ℤ) ≤ (X.streams.box t).upper j - (X.streams.box t).lower j) ∧
        (∀ t, ∃ k : Fin 2, X.streams.normal t = movie.succAbove (normal k) ∧
          (X.streams.box t).lower (X.streams.normal t) = (C.face k).lower (normal k) ∧
          (X.streams.box t).upper (X.streams.normal t) = (C.face k).upper (normal k) ∧
          B.lower (normal k) + (margin : ℤ) ≤ (X.streams.box t).lower (X.streams.normal t) ∧
          (X.streams.box t).upper (X.streams.normal t) + (margin : ℤ) ≤ B.upper (normal k)) ∧
        (∀ t, (X.streams.footprint t).SeparatedBy C.original.footprint clear) ∧
        (Pairwise fun t v => (X.streams.footprint t).SeparatedBy (X.streams.footprint v) guard) ∧
        finiteRegionCharge P X.ports =
          finiteRegionCharge P (literalTailRegion movie cut (start + (height : ℤ)) C.directBase) ∧
        (∀ t, if s 0 then (X.streams.footprint t).upper 0 + (clear : ℤ) ≤ C.original.footprint.lower 0
          else C.original.footprint.upper 0 + (clear : ℤ) ≤ (X.streams.footprint t).lower 0) ∧
        (∀ t, EventStreamProtection B movie (X.streams.box t) (X.streams.normal t) buffer guard) := by
  obtain ⟨front, minimum, rear, radius, hFront, hMin, hRear, hRadius, solve⟩ :=
    exists_wallDirectStartingStage_four hP M hM width hWidth retile guard hGuard
  let thin : ℤ := 2 * (radius + 1) + (M : ℤ)
  let aperture := max (max front minimum) thin.toNat
  let need (clear : ℕ) (j : Fin 3) :=
    if j = 0 then max aperture (2 * ((clear : ℤ) + radius + 1) + (M : ℤ)).toNat else aperture
  have hAp : 0 < aperture := hFront.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have hApNeed (clear : ℕ) (j : Fin 3) : aperture ≤ need clear j := by
    by_cases hj : j = 0 <;> simp [need, hj]
  refine ⟨front, rear, aperture, need, hFront, hRear, hAp, hApNeed,
    fun clear j hj => if_neg hj, ?_⟩
  intro a s f L w u B clear margin buffer movie start cut height scale C widths hNest hBase hBuf hSame hF hWidths hb ha
  have hMinAp : minimum ≤ aperture := (le_max_right _ _).trans (le_max_left _ _)
  have hFrontAp : front ≤ aperture := (le_max_left _ _).trans (le_max_left _ _)
  have hFoot (j : Fin 3) : aperture ≤ C.footprintWidth j := (le_max_left _ _).trans (hF j)
  have hW (k : Fin 2) : aperture ≤ C.collarWidth k ∧ (M : ℕ) ∣ C.collarWidth k := by
    have h : k = 0 ∨ k = 1 := by omega
    rcases h with rfl | rfl
    · exact ⟨(hApNeed clear 1).trans (hWidths 1).1, (hWidths 1).2.1⟩
    · exact ⟨(hApNeed clear 2).trans (hWidths 2).1, (hWidths 2).2.1⟩
  have hU0 : aperture ≤ u 0 ∧ (M : ℕ) ∣ u 0 := ⟨(hApNeed clear 0).trans (hWidths 0).1, (hWidths 0).2.1⟩
  have hU (k : Fin 2) : C.extensionWidth k = u 0 := by
    have h : k = 0 ∨ k = 1 := by omega
    rcases h with rfl | rfl
    · rfl
    · exact hSame.symm
  have hUClear (k : Fin 2) : 2 * ((clear : ℤ) + radius + 1) + (M : ℤ) ≤ (C.extensionWidth k : ℤ) := by
    have h := (hWidths 0).1
    change max aperture (2 * ((clear : ℤ) + radius + 1) + (M : ℤ)).toNat ≤ u 0 at h
    have hh := (le_max_right _ _).trans h
    rw [hU k]
    omega
  have hThin (j : Fin 3) (_hj : j ≠ 0) :
      2 * (radius + 1) + (M : ℤ) ≤ (C.footprintWidth j : ℤ) := by
    have h : thin.toNat ≤ C.footprintWidth j := (le_max_right _ _).trans (hFoot j)
    change thin ≤ _
    omega
  have hFar (k : Fin 2) :
      (margin : ℤ) ≤ (C.carrierWidth (normal k) : ℤ) - C.footprintWidth (normal k) - C.collarWidth k := by
    have h : k = 0 ∨ k = 1 := by omega
    rcases h with rfl | rfl
    · have h := (hWidths 1).2.2
      change f 1 + w 0 + margin ≤ L 1 at h
      change (margin : ℤ) ≤ L 1 - (f 1 : ℤ) - w 0
      omega
    · have h := (hWidths 2).2.2
      change f 2 + w 1 + margin ≤ L 2 at h
      change (margin : ℤ) ≤ L 2 - (f 2 : ℤ) - w 1
      omega
  have hNear (k : Fin 2) : (margin : ℤ) ≤ (C.footprintWidth (normal k) : ℤ) :=
    Int.ofNat_le.mpr ((le_max_right _ _).trans (hF (normal k)))
  have periodW (k : Fin 2) : 0 < C.collarWidth k ∧ (M : ℕ) ∣ C.collarWidth k :=
    ⟨hAp.trans_le (hW k).1, (hW k).2⟩
  have periodU (k : Fin 2) : (M : ℕ) ∣ C.extensionWidth k := (hU k).symm ▸ hU0.2
  obtain ⟨boundsExt, boundsCorner, _⟩ := C.positivePiece_widths aperture hFoot
    (fun k => (hW k).1) (fun k => (hU k).symm ▸ hU0.1)
  have hFace (k : Fin 2) : (C.face k).IsNestedIn B := by
    apply HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset
    · intro j
      apply sub_pos.mp
      by_cases hn : j = normal k
      · subst j
        rw [C.face_normal_width]
        exact Int.natCast_pos.mpr (periodW k).1
      · by_cases hx : j = 0
        · subst j
          have h := hFoot 0
          have hf := Int.ofNat_lt.mpr (hAp.trans_le h)
          have he := Int.natCast_nonneg (C.extensionWidth k)
          fin_cases k <;> simp [face, openCornerRect_width, Nat.cast_add] <;> omega
        · rw [C.face_other_width k j hx hn]
          exact Int.natCast_pos.mpr (hAp.trans_le (hFoot j))
    · apply Finset.Subset.trans _ hBase
      fin_cases k
      · exact Finset.subset_union_left.trans Finset.subset_union_left
      · exact Finset.subset_union_right.trans Finset.subset_union_left
  obtain ⟨X, hCount, hWidths, hEnds, hOwn, hPair, hCharge, hX, hInset⟩ :=
    solve C B clear margin movie start cut height scale (Int.natCast_nonneg _) hNest hFace hNear hFar periodW
      periodU hUClear hThin (fun j => (Int.ofNat_le.mpr hMinAp).trans (boundsCorner j))
      (fun k j => (Int.ofNat_le.mpr hFrontAp).trans (boundsExt k j)) hb ha
  refine ⟨X, hCount, hWidths, hEnds, hOwn, hPair, hCharge, hX, ?_⟩
  intro t
  obtain ⟨k, hAxis, hL, hU, hlo, hhi⟩ := hEnds t
  have hb' := Int.ofNat_le.mpr hBuf
  refine ⟨?_, ?_, hInset t, ?_⟩
  · intro j hj
    have e : j = normal k := Fin.succAbove_right_injective (hj.trans hAxis)
    subst j
    exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
  · intro j hj
    have e : j = normal k := Fin.succAbove_right_injective (hj.trans hAxis)
    subst j
    exact Or.inl (by omega)
  · intro j hj hTouch
    have e : j = normal k := Fin.succAbove_right_injective (hj.trans hAxis)
    subst j
    have hPos := X.streams.normal_pos t
    change (X.streams.box t).lower (movie.succAbove (normal k)) = B.lower (normal k) ∨
      (X.streams.box t).upper (movie.succAbove (normal k)) = B.upper (normal k) at hTouch
    change (buffer : ℤ) ≤ (X.streams.box t).upper (movie.succAbove (normal k)) -
      (X.streams.box t).lower (movie.succAbove (normal k))
    rw [← hAxis] at hTouch ⊢
    rcases hTouch with h | h <;> omega

end ContinuousRectangleTilings.StartingColumnCollar

end

theorem solution : type_of% @ContinuousRectangleTilings.StartingColumnCollar.exists_wallDirectStartingStage_from_selectedWidths_four_p2mProof_6eadd911ebe8 := @ContinuousRectangleTilings.StartingColumnCollar.exists_wallDirectStartingStage_from_selectedWidths_four_p2mProof_6eadd911ebe8
