-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_projectedNativeStages_three
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:10:04.027463+00:00
-- url     : https://prove2.me/submissions/b8f933df-5fb8-49c7-abe6-fddd03530774

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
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
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_d5.hex_90.Def_RectangleTilingsPhaseAxisRotation
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_bc.hex_bd.Def_RectangleTilingsBilateralInsetCapPartition
import Definitions.hex_52.hex_da.Def_RectangleTilingsProducerCollarInventory
import Definitions.hex_9f.hex_b0.Def_RectangleTilingsNativeProducerOrientation
import Definitions.hex_ff.hex_74.Def_RectangleTilingsPhaseWrapperRestore
import Definitions.hex_75.hex_52.Def_RectangleTilingsPhaseStationaryCells
import Definitions.hex_20.hex_f5.Def_RectangleTilingsSelectedWrapperPhaseSlices
import Definitions.hex_a3.hex_58.Def_RectangleTilingsCapCornerReservedBand
import Definitions.hex_16.hex_99.Def_RectangleTilingsPaletteBoundaryGaps
import Definitions.hex_7b.hex_2c.Def_RectangleTilingsCoarseWholeFingerRooms
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_d8.hex_ee.Def_RectangleTilingsPrivateSpinePlacement
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_70.hex_6a.Def_RectangleTilingsPrivateColumnPlacement
import Definitions.hex_9f.hex_b5.Def_RectangleTilingsRodPrivateColumns
import Definitions.hex_b9.hex_67.Def_RectangleTilingsTerminalEscapes
import Definitions.hex_bd.hex_60.Def_RectangleTilingsPrivateWrapperPlacement
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_29.hex_0e.Def_RectangleTilingsPrivateColumnDeparture
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_3b.hex_fd.Def_RectangleTilingsWholeFingerPositiveOutlets
import Definitions.hex_67.hex_c8.Def_RectangleTilingsNativeRegularEndpoints
import Definitions.hex_a7.hex_ef.Def_RectangleTilingsProjectedNativeStage
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_de.hex_c3.Def_RectangleTilingsRodTerminalEscapes
import Definitions.hex_7d.hex_7c.Def_RectangleTilingsRegularGrid
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_3b.hex_b0.Def_RectangleTilingsMarkedNativeEscapes
import Definitions.hex_d5.hex_51.Def_RectangleTilingsTerminalEscapePartition
import Definitions.hex_1c.hex_30.Def_RectangleTilingsPrivateColumnComb
import Definitions.hex_65.hex_62.Def_RectangleTilingsPrivateCommonInterval
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_fc.hex_1c.Def_RectangleTilingsProjectedSpineScales
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_db.hex_da.Def_RectangleTilingsClippedBoxRemoval
import Theorems.hex_49.hex_ec.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_realizedNativePhaseOutlets_three
import Theorems.hex_e6.hex_56.Thm_ContinuousRectangleTilings_TerminalEscapes_exists_escape_with_upper_period_margin
import Theorems.hex_02.hex_11.Thm_ContinuousRectangleTilings_PrivateCommonInterval_exists_common_interval
import Theorems.hex_df.hex_4d.Thm_ContinuousRectangleTilings_exists_rawWholeFingerRooms_period_strict_with_normal_bounds
import Theorems.hex_c9.hex_ca.Thm_ContinuousRectangleTilings_RawWholeFingerGeometry_exists_coarse_normal_cuts
import Theorems.hex_18.hex_a3.Thm_ContinuousRectangleTilings_RawWholeFingerGeometry_coarsen_normal_rooms

/-!
# Finite residue-correct endpoint avoidance

The first candidate is the least point of the desired residue class in
the search interval. Choose the stride to be a multiple of the period
larger than twice the clearance, so each forbidden level excludes at
most one candidate.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

















/-- Choose all endpoints within their own translated search intervals and
residues. The available width depends on bounds for the two finite lists. -/
theorem exists_residueCorrect_separated_endpoints {ι : Type*} [DecidableEq ι]
    (requests : Finset ι) (levels : Finset ℤ) (N K M g : ℕ)
    (start residue : ι → ℤ) (hcount : requests.card ≤ N)
    (hcard : levels.card ≤ K) (hM : 0 < M) :
    ∃ endpoint : ι → ℤ,
      (∀ i ∈ requests, start i ≤ endpoint i ∧
        endpoint i < start i + (endpointAvoidanceWidth (K + N) M g : ℤ) ∧
        Int.ModEq (M : ℤ) (endpoint i) (residue i) ∧
        ∀ a ∈ levels, (g : ℤ) < |endpoint i - a|) ∧
      ∀ i ∈ requests, ∀ j ∈ requests, i ≠ j → (g : ℤ) < |endpoint i - endpoint j| := by
  classical
  let good (endpoint : ι → ℤ) (i : ι) := start i ≤ endpoint i ∧
    endpoint i < start i + (endpointAvoidanceWidth (K + N) M g : ℤ) ∧
    Int.ModEq (M : ℤ) (endpoint i) (residue i) ∧ ∀ a ∈ levels, (g : ℤ) < |endpoint i - a|
  have chooseOn (s : Finset ι) (hsub : s ⊆ requests) :
      ∃ endpoint : ι → ℤ, (∀ i ∈ s, good endpoint i) ∧
        ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (g : ℤ) < |endpoint i - endpoint j| := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert i s hi ih =>
      have hs : s ⊆ requests := fun _ hp => hsub (Finset.mem_insert_of_mem hp)
      obtain ⟨old, hold, hdisj⟩ := ih hs
      let extra := levels ∪ s.image old
      have hsize : extra.card ≤ K + N :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add hcard
          ((Finset.card_image_le).trans ((Finset.card_le_card hs).trans hcount)))
      obtain ⟨z, hlo, hhi, hmod, hclear⟩ := exists_residueCorrect_avoiding_endpoints
        extra (K + N) M g (start i) (residue i) hsize hM
      let next := Function.update old i z
      have hnext : next i = z := Function.update_self _ _ _
      have hprev (j : ι) (hj : j ∈ s) : next j = old j := by
        have hne : j ≠ i := fun he => hi (he ▸ hj)
        simp [next, hne]
      have hnewPrev (j : ι) (hj : j ∈ s) : (g : ℤ) < |z - old j| :=
        hclear _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩))
      refine ⟨next, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with he | hjs
        · subst j
          simpa [good, hnext] using
            (show good (fun _ => z) i from ⟨hlo, hhi, hmod,
              fun a ha => hclear a (Finset.mem_union_left _ ha)⟩)
        · simpa only [good, hprev j hjs] using hold j hjs
      · intro j hj k hk hjk
        rcases Finset.mem_insert.mp hj with he | hjs
        · subst j
          have hks : k ∈ s := (Finset.mem_insert.mp hk).resolve_left (Ne.symm hjk)
          simpa only [hnext, hprev k hks] using hnewPrev k hks
        · rcases Finset.mem_insert.mp hk with he | hks
          · subst k
            rw [hprev j hjs, hnext, abs_sub_comm]
            exact hnewPrev j hjs
          · rw [hprev j hjs, hprev k hks]
            exact hdisj j hjs k hks hjk
  exact chooseOn requests (fun _ h => h)



end ContinuousRectangleTilings

/-!
# Literal three-piece terminal escapes

A source room and its private column have globally clear transverse
projections against the foreign columns. A bounded search supplies one
clear horizontal bridge. The resulting three boxes share that actual
horizontal band; no unverified planar detour is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace ContinuousRectangleTilings.TerminalEscapes

open SparseDetours



























/-- The whole local connector lies in a bounded enlargement of the
literal terminal room. This bound is fixed before channel clearance. -/
theorem pieces_local_bound (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y D R : ℤ)
    (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hT : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j)
    (hQ : ∀ j, |q j - T.lower j| ≤ D) (hy : |y - T.lower 1| ≤ R) :
    ∀ k j, T.lower j - (D + R) ≤ (piece a T q y k).lower j ∧
      (piece a T q y k).upper j ≤ T.upper j + (D + R) := by
  intro k j
  have hq0 := abs_le.mp (hQ 0)
  have hq1 := abs_le.mp (hQ 1)
  have hy' := abs_le.mp hy
  have ht0 := hT 0
  have ht1 := hT 1
  fin_cases k <;> fin_cases j
  · change T.lower 0 - (D + R) ≤ T.lower 0 ∧ T.upper 0 ≤ T.upper 0 + (D + R)
    omega
  · change T.lower 1 - (D + R) ≤ min (T.lower 1) y ∧
      max (T.upper 1) (y + a) ≤ T.upper 1 + (D + R)
    exact ⟨le_min (by omega) (by omega), max_le (by omega) (by omega)⟩
  · change T.lower 0 - (D + R) ≤ min (T.lower 0) (q 0) ∧
      max (T.upper 0) (q 0 + a) ≤ T.upper 0 + (D + R)
    exact ⟨le_min (by omega) (by omega), max_le (by omega) (by omega)⟩
  · change T.lower 1 - (D + R) ≤ y ∧ y + a ≤ T.upper 1 + (D + R)
    omega
  · change T.lower 0 - (D + R) ≤ q 0 ∧ q 0 + a ≤ T.upper 0 + (D + R)
    omega
  · change T.lower 1 - (D + R) ≤ min (q 1) y ∧
      max (q 1) y + a ≤ T.upper 1 + (D + R)
    refine ⟨le_min (by omega) (by omega), ?_⟩
    rw [← max_add_add_right]
    exact max_le (by omega) (by omega)

/-- Large physical source clearance protects every actual local piece,
including from arbitrarily long channel carriers. -/
theorem separated_of_local_bound {d : ℕ} (T A O : HalfOpenLatticeBox d) (radius gap : ℤ)
    (hBound : ∀ j, T.lower j - radius ≤ A.lower j ∧ A.upper j ≤ T.upper j + radius)
    (hSep : T.SeparatedBy O (radius + gap)) : A.SeparatedBy O gap := by
  obtain ⟨j, hj | hj⟩ := hSep
  · exact ⟨j, Or.inl (by have := (hBound j).2; omega)⟩
  · exact ⟨j, Or.inr (by have := (hBound j).1; omega)⟩

theorem local_pieces_pair_separated {d : ℕ} (T U A B : HalfOpenLatticeBox d) (radius gap : ℤ)
    (hA : ∀ j, T.lower j - radius ≤ A.lower j ∧ A.upper j ≤ T.upper j + radius)
    (hB : ∀ j, U.lower j - radius ≤ B.lower j ∧ B.upper j ≤ U.upper j + radius)
    (hSep : T.SeparatedBy U (2 * radius + gap)) : A.SeparatedBy B gap := by
  obtain ⟨j, hj | hj⟩ := hSep
  · exact ⟨j, Or.inl (by have := (hA j).2; have := (hB j).1; omega)⟩
  · exact ⟨j, Or.inr (by have := (hB j).2; have := (hA j).1; omega)⟩

theorem tail_pieces_local_bound (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y D R start : ℤ)
    (height : ℕ) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hT : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j)
    (hQ : ∀ j, |q j - T.lower j| ≤ D) (hy : |y - T.lower 1| ≤ R) :
    ∀ k j, (tailPrismBox start height T).lower j - (D + R) ≤
        (tailPrismBox start height (piece a T q y k)).lower j ∧
      (tailPrismBox start height (piece a T q y k)).upper j ≤
        (tailPrismBox start height T).upper j + (D + R) := by
  intro k j
  refine Fin.cases ?_ (fun j => ?_) j
  · change start - (D + R) ≤ start ∧ start + (height : ℤ) ≤ start + height + (D + R)
    omega
  · exact pieces_local_bound a T q y D R hD hR hT hQ hy k j











end ContinuousRectangleTilings.TerminalEscapes

end

/-! Regular enclosures with explicit expansion, for unbounded rods. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings





theorem controlled_enclosures_separated {d : ℕ} (R S E F : HalfOpenLatticeBox d) (C gap : ℤ)
    (hE : ∀ j, E.upper j - R.upper j ≤ 3 * C ∧ R.lower j - E.lower j ≤ 3 * C)
    (hF : ∀ j, F.upper j - S.upper j ≤ 3 * C ∧ S.lower j - F.lower j ≤ 3 * C)
    (hSep : R.SeparatedBy S (6 * C + gap)) : E.SeparatedBy F gap := by
  obtain ⟨j, hs | hs⟩ := hSep
  · exact ⟨j, Or.inl (by have he := hE j; have hf := hF j; omega)⟩
  · exact ⟨j, Or.inr (by have he := hE j; have hf := hF j; omega)⟩

theorem controlled_enclosure_avoids {d : ℕ} (R E W : HalfOpenLatticeBox d) (C gap : ℤ)
    (hE : ∀ j, E.upper j - R.upper j ≤ 3 * C ∧ R.lower j - E.lower j ≤ 3 * C)
    (hSep : R.SeparatedBy W (3 * C + gap)) : E.SeparatedBy W gap := by
  obtain ⟨j, hs | hs⟩ := hSep
  · exact ⟨j, Or.inl (by have he := hE j; omega)⟩
  · exact ⟨j, Or.inr (by have he := hE j; omega)⟩

end ContinuousRectangleTilings

end

/-!
# Inward private-column placement with short-coordinate exclusions

Each transverse coordinate has its own finite forbidden interval list.
Thus a long rod is excluded using its bounded short coordinate, without
bounding its length. All chosen columns are separated in both coordinates.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings.PrivateColumnPlacement

open SparseDetours



private theorem clamp_near (lo hi anchor margin baseLo baseHi : ℤ) (a : ℕ)
    (hMargin : 0 ≤ margin) (hlo : lo = baseLo + margin) (hhi : hi = baseHi - a - margin)
    (hRange : lo ≤ hi) (hAnchor : baseLo ≤ anchor ∧ anchor + (a : ℤ) ≤ baseHi) :
    lo ≤ max lo (min hi anchor) ∧ max lo (min hi anchor) ≤ hi ∧
      |max lo (min hi anchor) - anchor| ≤ margin := by
  by_cases hL : anchor < lo
  · have hAH : anchor ≤ hi := by omega
    rw [min_eq_right hAH, max_eq_left hL.le]
    exact ⟨le_rfl, hRange, abs_le.mpr (by constructor <;> omega)⟩
  by_cases hH : hi < anchor
  · rw [min_eq_left hH.le, max_eq_right hRange]
    exact ⟨hRange, le_rfl, abs_le.mpr (by constructor <;> omega)⟩
  · rw [min_eq_right (by omega), max_eq_right (by omega)]
    exact ⟨by omega, by omega, by simp; exact hMargin⟩

private theorem exists_inward_endpoints {ι κ : Type} (requests : Finset κ) (I : Finset ι)
    (lower upper : ι → ℤ) (N K M width a gap : ℕ) (hM : 0 < M)
    (hN : requests.card ≤ N) (hK : I.card ≤ K)
    (hWidth : ∀ i ∈ I, upper i - lower i ≤ (width : ℤ))
    (lo hi : ℤ) (anchor residue : κ → ℤ)
    (hAnchor : ∀ t ∈ requests, lo ≤ anchor t ∧ anchor t ≤ hi)
    (hRoom : 2 * (lookupWidth N K M width a gap : ℤ) ≤ hi - lo) :
    ∃ position : κ → ℤ,
      (∀ t ∈ requests, lo ≤ position t ∧ position t ≤ hi ∧
        |position t - anchor t| ≤ (lookupWidth N K M width a gap : ℤ) ∧
        Int.ModEq (M : ℤ) (position t) (residue t) ∧
        ∀ i ∈ I, position t + (a : ℤ) + gap ≤ lower i ∨ upper i + (gap : ℤ) ≤ position t) ∧
      ∀ s ∈ requests, ∀ t ∈ requests, s ≠ t →
        position s + (a : ℤ) + gap ≤ position t ∨ position t + (a : ℤ) + gap ≤ position s := by
  classical
  let W := (lookupWidth N K M width a gap : ℤ)
  have hW : 0 ≤ W := Int.natCast_nonneg _
  let start (t : κ) := if anchor t + W ≤ hi then anchor t else anchor t - W
  have hStart (t : κ) (ht : t ∈ requests) : lo ≤ start t ∧ start t + W ≤ hi := by
    have htA := hAnchor t ht
    by_cases hf : anchor t + W ≤ hi
    · simp only [start, if_pos hf]
      exact ⟨htA.1, hf⟩
    · simp only [start, if_neg hf]
      change 2 * W ≤ hi - lo at hRoom
      omega
  let levels := I.image lower
  have hLevels : levels.card ≤ K := Finset.card_image_le.trans hK
  obtain ⟨z, hz, hPair⟩ := exists_residueCorrect_separated_endpoints requests levels N K M
    (width + a + gap) start residue hN hLevels hM
  refine ⟨z, ?_, ?_⟩
  · intro t ht
    obtain ⟨hzLo, hzHi, hzMod, hzClear⟩ := hz t ht
    have hs := hStart t ht
    change start t ≤ z t at hzLo
    change z t < start t + W at hzHi
    have hNear : |z t - anchor t| ≤ W := by
      apply abs_le.mpr
      by_cases hf : anchor t + W ≤ hi <;> simp only [start, hf, if_true, if_false] at hzLo hzHi <;> omega
    refine ⟨by omega, by omega, hNear, hzMod, ?_⟩
    intro i hiI
    have hc := hzClear (lower i) (Finset.mem_image.mpr ⟨i, hiI, rfl⟩)
    have hw := hWidth i hiI
    push_cast at hc
    rcases le_total (z t) (lower i) with hl | hl
    · rw [abs_of_nonpos (by omega)] at hc
      left
      omega
    · rw [abs_of_nonneg (by omega)] at hc
      right
      omega
  · intro s hs t ht hst
    have hc := hPair s hs t ht hst
    push_cast at hc
    rcases le_total (z s) (z t) with hl | hl
    · rw [abs_of_nonpos (by omega)] at hc
      left
      omega
    · rw [abs_of_nonneg (by omega)] at hc
      right
      omega

/-- All private column footprints are actually selected within uniformly
bounded distance of their terminal anchors. Exclusions are supplied only
in the short coordinates of rods; different coordinate lists are allowed.
The positive boundary margin is obtained even for boundary terminals. -/
theorem exists_private_columns {ι κ : Type} (requests : Finset κ)
    (forbidden : Fin 2 → Finset ι) (O : ι → HalfOpenLatticeBox 2)
    (N K M width a gap margin : ℕ) (hM : 0 < M)
    (hN : requests.card ≤ N) (hK : ∀ j, (forbidden j).card ≤ K)
    (hWidth : ∀ j, ∀ i ∈ forbidden j, (O i).upper j - (O i).lower j ≤ (width : ℤ))
    (B : HalfOpenLatticeBox 2) (anchor residue : κ → Site 2)
    (hAnchor : ∀ t ∈ requests, ∀ j, B.lower j ≤ anchor t j ∧ anchor t j + (a : ℤ) ≤ B.upper j)
    (hRoom : ∀ j, 2 * (lookupWidth N K M width a gap : ℤ) + a + 2 * margin ≤ B.upper j - B.lower j) :
    ∃ column : κ → Site 2,
      (∀ t ∈ requests, ∀ j, B.lower j + (margin : ℤ) ≤ column t j ∧
        column t j + (a : ℤ) + margin ≤ B.upper j ∧
        |column t j - anchor t j| ≤ (lookupWidth N K M width a gap : ℤ) + margin ∧
        Int.ModEq (M : ℤ) (column t j) (residue t j) ∧
        ∀ i ∈ forbidden j, corridorClear a gap (O i) j (column t j)) ∧
      ∀ s ∈ requests, ∀ t ∈ requests, s ≠ t → ∀ j,
        column s j + (a : ℤ) + gap ≤ column t j ∨
          column t j + (a : ℤ) + gap ≤ column s j := by
  classical
  let lo (j : Fin 2) := B.lower j + (margin : ℤ)
  let hi (j : Fin 2) := B.upper j - (a : ℤ) - margin
  let center (t : κ) (j : Fin 2) := max (lo j) (min (hi j) (anchor t j))
  have hClamp (t : κ) (ht : t ∈ requests) (j : Fin 2) :
      lo j ≤ center t j ∧ center t j ≤ hi j ∧ |center t j - anchor t j| ≤ (margin : ℤ) := by
    apply clamp_near _ _ _ _ _ _ a (Int.natCast_nonneg _) rfl rfl ?_ (hAnchor t ht j)
    have hr := hRoom j
    have hw := Int.natCast_nonneg (lookupWidth N K M width a gap)
    omega
  have hChoose (j : Fin 2) : ∃ position : κ → ℤ,
      (∀ t ∈ requests, lo j ≤ position t ∧ position t ≤ hi j ∧
        |position t - center t j| ≤ (lookupWidth N K M width a gap : ℤ) ∧
        Int.ModEq (M : ℤ) (position t) (residue t j) ∧
        ∀ i ∈ forbidden j, position t + (a : ℤ) + gap ≤ (O i).lower j ∨
          (O i).upper j + (gap : ℤ) ≤ position t) ∧
      ∀ s ∈ requests, ∀ t ∈ requests, s ≠ t →
        position s + (a : ℤ) + gap ≤ position t ∨ position t + (a : ℤ) + gap ≤ position s := by
    apply exists_inward_endpoints requests (forbidden j) (fun i => (O i).lower j)
      (fun i => (O i).upper j) N K M width a gap hM hN (hK j) (hWidth j)
      (lo j) (hi j) (fun t => center t j) (fun t => residue t j)
    · intro t ht
      exact ⟨(hClamp t ht j).1, (hClamp t ht j).2.1⟩
    · have hr := hRoom j
      dsimp [lo, hi]
      omega
  choose position hPosition using hChoose
  refine ⟨fun t j => position j t, ?_, ?_⟩
  · intro t ht j
    change B.lower j + (margin : ℤ) ≤ position j t ∧
      position j t + (a : ℤ) + margin ≤ B.upper j ∧
      |position j t - anchor t j| ≤ (lookupWidth N K M width a gap : ℤ) + margin ∧
      Int.ModEq (M : ℤ) (position j t) (residue t j) ∧
      ∀ i ∈ forbidden j, corridorClear a gap (O i) j (position j t)
    obtain ⟨hl, hu, hn, hm, hc⟩ := (hPosition j).1 t ht
    have hTri := abs_sub_le (position j t) (center t j) (anchor t j)
    have hC := (hClamp t ht j).2.2
    refine ⟨hl, ?_, by omega, hm, hc⟩
    change position j t ≤ B.upper j - (a : ℤ) - margin at hu
    omega
  · intro s hs t ht hst j
    exact (hPosition j).2 s hs t ht hst

end ContinuousRectangleTilings.PrivateColumnPlacement

end

/-!
# Actual private columns avoiding arbitrarily long rods

The target normal coordinate is zero. A rod of normal direction one is
excluded only in coordinate two, and conversely. A zero-normal rod is
excluded in both bounded transverse coordinates. Terminal-room projections
are excluded in both coordinates as needed by the literal local escapes.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings.RodPrivateColumns

open SparseDetours PrivateColumnPlacement







theorem column_avoids_rod (a gap : ℕ) (q : Site 2) (R : HalfOpenLatticeBox 3) (normal : Fin 3)
    (hClear : ∀ j : Fin 2, normal ≠ j.succ → corridorClear a gap (transverse R) j (q j))
    (start : ℤ) (height : ℕ) :
    (tailPrismBox start height (square a q)).SeparatedBy R gap := by
  by_cases hn : normal = (1 : Fin 3)
  · have hc := hClear 1 (by rw [hn]; decide)
    exact ⟨2, hc⟩
  · have hc := hClear 0 hn
    exact ⟨1, hc⟩



end ContinuousRectangleTilings.RodPrivateColumns

end

/-! Preserve every true short-coordinate exclusion of chosen private columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings.RodPrivateColumns

open SparseDetours PrivateColumnPlacement

/-- The retained coordinate exclusions, rather than only full-column
disjointness, also certify the later common stems and spine. Rod normal
lengths never enter the selection bound. -/
theorem exists_columns_with_short_clearance {κ ι : Type} (I : Finset κ) (J : Finset ι)
    (T : κ → HalfOpenLatticeBox 2) (R : ι → HalfOpenLatticeBox 3) (normal : ι → Fin 3)
    (B : HalfOpenLatticeBox 2) (N K M width a gap margin : ℕ)
    (hM : 0 < M) (hN : I.card ≤ N) (hK : J.card ≤ K)
    (hT : ∀ t ∈ I, (T t).IsNestedIn B)
    (hFat : ∀ t ∈ I, ∀ j, (a : ℤ) ≤ (T t).upper j - (T t).lower j)
    (hWidth : ∀ t ∈ I, ∀ j, (T t).upper j - (T t).lower j ≤ (width : ℤ))
    (hRodWidth : ∀ r ∈ J, ∀ j, j ≠ normal r → (R r).upper j - (R r).lower j ≤ (width : ℤ))
    (hRoom : ∀ j, 2 * (lookupWidth N (N + K) M width a gap : ℤ) + a + 2 * margin ≤ B.upper j - B.lower j) :
    ∃ q : κ → Site 2,
      (∀ t ∈ I, ∀ j, B.lower j + (margin : ℤ) ≤ q t j ∧
        q t j + (a : ℤ) + margin ≤ B.upper j ∧
        |q t j - (T t).lower j| ≤ (lookupWidth N (N + K) M width a gap : ℤ) + margin ∧
        Int.ModEq (M : ℤ) (q t j) ((T t).lower j)) ∧
      (∀ t ∈ I, ∀ s ∈ I, ∀ j, corridorClear a gap (T s) j (q t j)) ∧
      (∀ s ∈ I, ∀ t ∈ I, s ≠ t → ∀ j,
        q s j + (a : ℤ) + gap ≤ q t j ∨ q t j + (a : ℤ) + gap ≤ q s j) ∧
      (∀ t ∈ I, ∀ r ∈ J, ∀ j : Fin 2, normal r ≠ j.succ →
        corridorClear a gap (transverse (R r)) j (q t j)) ∧
      ∀ t ∈ I, ∀ r ∈ J, ∀ start height,
        (tailPrismBox start height (square a (q t))).SeparatedBy (R r) gap := by
  classical
  let F := forbidden I J normal
  let O := obstacle T R
  have hCount (j : Fin 2) : (F j).card ≤ N + K := by
    dsimp [F, forbidden]
    rw [Finset.card_disjSum]
    exact Nat.add_le_add hN ((Finset.card_le_card (Finset.filter_subset _ _)).trans hK)
  have hBounds (j : Fin 2) (i : κ ⊕ ι) (hi : i ∈ F j) :
      (O i).upper j - (O i).lower j ≤ (width : ℤ) := by
    cases i with
    | inl t => exact hWidth t (Finset.inl_mem_disjSum.mp hi) j
    | inr r =>
      have hr := Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hi)
      exact hRodWidth r hr.1 j.succ hr.2.symm
  have hAnchor (t : κ) (ht : t ∈ I) (j : Fin 2) :
      B.lower j ≤ (T t).lower j ∧ (T t).lower j + (a : ℤ) ≤ B.upper j := by
    have hn := hT t ht j
    have hf := hFat t ht j
    omega
  obtain ⟨q, hQ, hPair⟩ := exists_private_columns I F O N (N + K) M width a gap margin hM hN
    hCount hBounds B (fun t => (T t).lower) (fun t => (T t).lower) hAnchor hRoom
  have hShort (t : κ) (ht : t ∈ I) (r : ι) (hr : r ∈ J) (j : Fin 2) (hj : normal r ≠ j.succ) :
      corridorClear a gap (transverse (R r)) j (q t j) :=
    (hQ t ht j).2.2.2.2 (.inr r) (Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨hr, hj⟩))
  refine ⟨q, ?_, ?_, hPair, hShort, ?_⟩
  · intro t ht j
    exact ⟨(hQ t ht j).1, (hQ t ht j).2.1, (hQ t ht j).2.2.1, (hQ t ht j).2.2.2.1⟩
  · intro t ht s hs j
    exact (hQ t ht j).2.2.2.2 (.inl s) (Finset.inl_mem_disjSum.mpr hs)
  · intro t ht r hr start height
    exact column_avoids_rod a gap (q t) (R r) (normal r) (hShort t ht r hr) start height

end ContinuousRectangleTilings.RodPrivateColumns

end

/-! Select a true common spine band against the complete rod inventory. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings.PrivateSpinePlacement

open SparseDetours TerminalEscapes RodPrivateColumns



/-- The common movie interval avoids all non-target-normal rods. The
remaining target-normal rods are excluded by their bounded y intervals,
while the actual retained x clearances certify every straight stem. -/
theorem exists_spine_avoiding_complete_rods {κ ι : Type} (I : Finset κ) (J : Finset ι)
    (q : κ → Site 2) (R : ι → HalfOpenLatticeBox 3) (normal : ι → Fin 3)
    (B : HalfOpenLatticeBox 2) (N K M width a gap margin : ℕ)
    (hM : 0 < M) (hN : I.card ≤ N) (hK : J.card ≤ K)
    (hRodWidth : ∀ r ∈ J, normal r = 0 → (R r).upper 2 - (R r).lower 2 ≤ (width : ℤ))
    (hRoom : 2 * searchRadius N K M width a gap + a + 2 * margin ≤ B.upper 1 - B.lower 1)
    (hShortX : ∀ t ∈ I, ∀ r ∈ J, normal r = 0 → corridorClear a gap (transverse (R r)) 0 (q t 0))
    (level : ℤ) (length : ℕ) (left right : ℤ)
    (hNonTarget : ∀ r ∈ J, normal r ≠ 0 → level + (length : ℤ) + gap ≤ (R r).lower 0 ∨
      (R r).upper 0 + (gap : ℤ) ≤ level) :
    ∃ s : ℤ, B.lower 1 + (margin : ℤ) ≤ s ∧ s + (a : ℤ) + margin ≤ B.upper 1 ∧
      |s - (B.lower 1 + (margin : ℤ))| ≤ searchRadius N K M width a gap ∧
      Int.ModEq (M : ℤ) s (B.lower 1 + (margin : ℤ)) ∧
      (∀ t ∈ I, q t 1 + (a : ℤ) + gap ≤ s ∨ s + (a : ℤ) + gap ≤ q t 1) ∧
      (∀ r ∈ J, normal r = 0 → corridorClear a gap (transverse (R r)) 1 s) ∧
      (∀ t ∈ I, ∀ r ∈ J,
        (tailPrismBox level length (PrivateColumnComb.stem a (q t) s)).SeparatedBy (R r) gap) ∧
      ∀ r ∈ J, (tailPrismBox level length (PrivateColumnComb.spine a left right s)).SeparatedBy (R r) gap := by
  classical
  let F := I.disjSum (J.filter fun r => normal r = 0)
  let O : κ ⊕ ι → HalfOpenLatticeBox 2 := Sum.elim (fun t => square a (q t)) (fun r => transverse (R r))
  have hCount : F.card ≤ N + K := by
    dsimp [F]
    rw [Finset.card_disjSum]
    exact Nat.add_le_add hN ((Finset.card_le_card (Finset.filter_subset _ _)).trans hK)
  have hWidth (r : κ ⊕ ι) (hr : r ∈ F) : (O r).upper 1 - (O r).lower 1 ≤ ((width + a : ℕ) : ℤ) := by
    cases r with
    | inl t =>
      change q t 1 + (a : ℤ) - q t 1 ≤ ((width + a : ℕ) : ℤ)
      push_cast
      omega
    | inr r =>
      have hh := Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hr)
      have hw := hRodWidth r hh.1 hh.2
      change (R r).upper 2 - (R r).lower 2 ≤ ((width + a : ℕ) : ℤ)
      push_cast
      omega
  have hReach : 0 ≤ searchRadius N K M width a gap := reach_nonneg _ _ _ _ _ hM
  have hAnchor : B.lower 1 + (margin : ℤ) ≤ B.upper 1 - (a : ℤ) - margin := by omega
  obtain ⟨s, hsLo, hsHi, hsNear, hsPhase, hsClear⟩ := exists_corridor_near F O (N + K) M (width + a) a gap hM
    1 hCount hWidth (B.lower 1 + margin) (B.upper 1 - a - margin) (B.lower 1 + margin)
    ⟨le_rfl, hAnchor⟩ (by change 2 * searchRadius N K M width a gap ≤ _; omega)
  have hRodY (r : ι) (hr : r ∈ J) (hn : normal r = 0) : corridorClear a gap (transverse (R r)) 1 s :=
    hsClear (.inr r) (Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨hr, hn⟩))
  refine ⟨s, hsLo, by omega, hsNear, hsPhase, ?_, hRodY, ?_, ?_⟩
  · intro t ht
    exact (hsClear (.inl t) (Finset.inl_mem_disjSum.mpr ht)).symm
  · intro t ht r hr
    by_cases hn : normal r = 0
    · refine ⟨1, ?_⟩
      have hx := hShortX t ht r hr hn
      by_cases h : q t 1 + (a : ℤ) ≤ s
      · simpa only [PrivateColumnComb.stem, h, if_true, TerminalEscapePartition.rectangle,
          Matrix.cons_val_zero] using hx
      · simpa only [PrivateColumnComb.stem, h, if_false, TerminalEscapePartition.rectangle,
          Matrix.cons_val_zero] using hx
    · exact ⟨0, hNonTarget r hr hn⟩
  · intro r hr
    by_cases hn : normal r = 0
    · exact ⟨2, hRodY r hr hn⟩
    · exact ⟨0, hNonTarget r hr hn⟩

end ContinuousRectangleTilings.PrivateSpinePlacement

end

/-! Actual selected private wrappers keep native escape bands away from the final partial grid cell. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings.RodTerminalEscapes

open SparseDetours PrivateColumnPlacement TerminalEscapes

theorem exists_escapes_of_columns_gridMargin {κ : Type} (I : Finset κ)
    (T : κ → HalfOpenLatticeBox 2) (B : HalfOpenLatticeBox 2) (q : κ → Site 2)
    (N M a gap : ℕ) (hM : 0 < M) (hCount : I.card ≤ N)
    (hT : ∀ t ∈ I, (T t).IsNestedIn B)
    (hFat : ∀ t ∈ I, ∀ j, (a : ℤ) ≤ (T t).upper j - (T t).lower j)
    (hQ : ∀ t ∈ I, ∀ j, B.lower j ≤ q t j ∧ q t j + (a : ℤ) ≤ B.upper j)
    (hClear : ∀ t ∈ I, ∀ s ∈ I, ∀ j, corridorClear a gap (T s) j (q t j))
    (hPair : ∀ s ∈ I, ∀ t ∈ I, s ≠ t → ∀ j,
      q s j + (a : ℤ) + gap ≤ q t j ∨ q t j + (a : ℤ) + gap ≤ q s j)
    (hRoom : 2 * reach N M a a gap + a ≤ B.upper 1 - B.lower 1) :
    ∃ level : κ → ℤ, EscapeSpec I T B q level N M a gap ∧
      ∀ t ∈ I, level t + (a : ℤ) + M ≤ B.upper 1 := by
  classical
  have hEsc (t : κ) (ht : t ∈ I) : ∃ y : ℤ,
      |y - (T t).lower 1| ≤ reach N M a a gap ∧
      Int.ModEq (M : ℤ) y ((T t).lower 1) ∧
      (∀ k j, B.lower j ≤ (piece a (T t) (q t) y k).lower j ∧
        (piece a (T t) (q t) y k).upper j ≤ B.upper j) ∧
      (∀ k j, (a : ℤ) ≤ (piece a (T t) (q t) y k).upper j - (piece a (T t) (q t) y k).lower j) ∧
      (∀ k s, s ∈ I.erase t → (piece a (T t) (q t) y k).SeparatedBy (square a (q s)) gap) ∧
      (T t).finsetCells ⊆ (piece a (T t) (q t) y 0).finsetCells ∧
      (square a (q t)).finsetCells ⊆ (piece a (T t) (q t) y 2).finsetCells ∧
      (∀ k, (piece a (T t) (q t) y k).lower 1 ≤ y ∧ y + a ≤ (piece a (T t) (q t) y k).upper 1) ∧
      y + (a : ℤ) + M ≤ B.upper 1 := by
    have hN : 0 < N := (Finset.card_pos.mpr ⟨t, ht⟩).trans_le hCount
    have hErase : (I.erase t).card ≤ N - 1 := by rw [Finset.card_erase_of_mem ht]; omega
    apply exists_escape_with_upper_period_margin (I.erase t) (fun s => square a (q s)) N M a a gap hM hN hErase ?_
      (T t) B (q t) (hT t ht) (hFat t ht) (hQ t ht) hRoom ?_ ?_
    · intro s hs
      change q s 1 + (a : ℤ) - q s 1 ≤ (a : ℤ)
      omega
    · intro s hs
      exact (hClear s (Finset.mem_erase.mp hs).2 t ht 0).symm
    · intro s hs
      exact hPair t ht s (Finset.mem_erase.mp hs).2 (Finset.mem_erase.mp hs).1.symm 0
  choose y hy using hEsc
  let level (t : κ) := if ht : t ∈ I then y t ht else 0
  have hLevel (t : κ) (ht : t ∈ I) : level t = y t ht := dif_pos ht
  refine ⟨level, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t ht
    rw [hLevel t ht]
    exact (hy t ht).1
  · intro t ht
    rw [hLevel t ht]
    exact (hy t ht).2.1
  · intro t ht
    rw [hLevel t ht]
    exact (hy t ht).2.2.1
  · intro t ht
    rw [hLevel t ht]
    exact (hy t ht).2.2.2.1
  · intro t ht k s hs hst
    rw [hLevel t ht]
    exact (hy t ht).2.2.2.2.1 k s (Finset.mem_erase.mpr ⟨hst, hs⟩)
  · intro t ht
    rw [hLevel t ht]
    exact (hy t ht).2.2.2.2.2.1
  · intro t ht
    rw [hLevel t ht]
    exact (hy t ht).2.2.2.2.2.2.1
  · intro t ht
    rw [hLevel t ht]
    exact (hy t ht).2.2.2.2.2.2.2.1
  · intro t ht
    rw [hLevel t ht]
    exact (hy t ht).2.2.2.2.2.2.2.2

theorem exists_marked_rod_terminal_escapes_gridMargin {κ ι : Type} (I : Finset κ) (J : Finset ι)
    (T : κ → HalfOpenLatticeBox 2) (R : ι → HalfOpenLatticeBox 3) (normal : ι → Fin 3)
    (own : κ → ι) (start : κ → ℤ) (height : κ → ℕ) (B : HalfOpenLatticeBox 2)
    (N K M width a gap margin : ℕ) (hM : 0 < M) (hN : I.card ≤ N) (hK : J.card ≤ K)
    (hT : ∀ t ∈ I, (T t).IsNestedIn B)
    (hFat : ∀ t ∈ I, ∀ j, (a : ℤ) ≤ (T t).upper j - (T t).lower j)
    (hWidth : ∀ t ∈ I, ∀ j, (T t).upper j - (T t).lower j ≤ (width : ℤ))
    (hRodWidth : ∀ r ∈ J, ∀ j, j ≠ normal r → (R r).upper j - (R r).lower j ≤ (width : ℤ))
    (hRoom : ∀ j, 2 * (lookupWidth N (N + K) M width a gap : ℤ) + a + 2 * margin ≤ B.upper j - B.lower j)
    (hEscapeRoom : 2 * reach N M a a gap + a ≤ B.upper 1 - B.lower 1)
    (hCarrierSep : ∀ t ∈ I, ∀ r ∈ J, r ≠ own t →
      (tailPrismBox (start t) (height t) (T t)).SeparatedBy (R r) (radius N K M width a gap margin + gap))
    (hTerminalSep : (I : Set κ).Pairwise fun s t =>
      (tailPrismBox (start s) (height s) (T s)).SeparatedBy
        (tailPrismBox (start t) (height t) (T t)) (2 * radius N K M width a gap margin + gap)) :
    ∃ q level, MarkedEscapeSpec I J T R normal own start height B N K M width a gap margin q level ∧
      ∀ t ∈ I, level t + (a : ℤ) + M ≤ B.upper 1 := by
  classical
  obtain ⟨q, hQ, hClear, hPair, hShort, hRod⟩ :=
    RodPrivateColumns.exists_columns_with_short_clearance I J T R normal B
      N K M width a gap margin hM hN hK hT hFat hWidth hRodWidth hRoom
  have hQInside (t : κ) (ht : t ∈ I) (j : Fin 2) : B.lower j ≤ q t j ∧ q t j + (a : ℤ) ≤ B.upper j := by
    have hh := hQ t ht j
    omega
  obtain ⟨level, hEsc, hUpper⟩ := exists_escapes_of_columns_gridMargin I T B q N M a gap hM hN hT hFat
    hQInside hClear hPair hEscapeRoom
  have hBounds (t : κ) (ht : t ∈ I) (k : Fin 3) (j : Fin 3) :=
    tail_pieces_local_bound a (T t) (q t) (level t)
      ((lookupWidth N (N + K) M width a gap : ℤ) + margin) (reach N M a a gap)
      (start t) (height t) (by positivity) (reach_nonneg N M a a gap hM) (hFat t ht)
      (fun j => (hQ t ht j).2.2.1) (hEsc.near t ht) k j
  refine ⟨q, level, ⟨hEsc, hQ, hClear, hPair, hShort, hRod, ?_, ?_, hBounds⟩, hUpper⟩
  · intro t ht r hr hrt k
    exact separated_of_local_bound _ _ _ _ _ (hBounds t ht k) (hCarrierSep t ht r hr hrt)
  · intro s hs t ht hst k l
    exact local_pieces_pair_separated _ _ _ _ _ _ (hBounds s hs k) (hBounds t ht l) (hTerminalSep hs ht hst)

end ContinuousRectangleTilings.RodTerminalEscapes

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes SparseDetours PrivateColumnPlacement RodTerminalEscapes

theorem exists_selectedPlacement_gridMargin {κ ι : Type} [Fintype κ]
    (J : Finset ι) (T : κ → HalfOpenLatticeBox 2) (R : ι → HalfOpenLatticeBox 3)
    (normal : ι → Fin 3) (own : κ → ι) (start : κ → ℤ) (height : κ → ℕ)
    (B : HalfOpenLatticeBox 2) (lower upper phase : ℤ)
    (N K : ℕ) (M : ℕ+) (width a gap margin length bound : ℕ)
    (hN : Fintype.card κ ≤ N) (hK : J.card ≤ K) (hLength : (M : ℕ) ∣ length)
    (hT : ∀ i, (T i).IsNestedIn B)
    (hFat : ∀ i j, (a : ℤ) ≤ (T i).upper j - (T i).lower j)
    (hWidth : ∀ i j, (T i).upper j - (T i).lower j ≤ (width : ℤ))
    (hRodWidth : ∀ r ∈ J, ∀ j, j ≠ normal r → (R r).upper j - (R r).lower j ≤ (width : ℤ))
    (hColumnRoom : ∀ j, 2 * (lookupWidth N (N + K) M width a gap : ℤ) + a + 2 * margin ≤ B.upper j - B.lower j)
    (hEscapeRoom : 2 * reach N M a a gap + a ≤ B.upper 1 - B.lower 1)
    (hSpineRoom : 2 * PrivateSpinePlacement.searchRadius N K M width a gap + a + 2 * margin ≤ B.upper 1 - B.lower 1)
    (hCarrierSep : ∀ i r, r ∈ J → r ≠ own i →
      (tailPrismBox (start i) (height i) (T i)).SeparatedBy (R r) (radius N K M width a gap margin + gap))
    (hTerminalSep : Pairwise fun i k =>
      (tailPrismBox (start i) (height i) (T i)).SeparatedBy
        (tailPrismBox (start k) (height k) (T k)) (2 * radius N K M width a gap margin + gap))
    (hNativeHeight : ∀ i, height i ≤ bound)
    (hRodMovie : ∀ r ∈ J, normal r ≠ 0 → (R r).upper 0 - (R r).lower 0 ≤ (bound : ℤ))
    (hMovieRoom : (PrivateCommonInterval.budget N K M length bound gap : ℤ) + M + 2 * margin ≤ upper - lower) :
    ∃ q y level spineY,
      SelectedPlacement J T R normal own start height B lower upper phase N K M width a gap margin length q y level spineY ∧
        ∀ i, y i + (a : ℤ) + M ≤ B.upper 1 := by
  classical
  have hCount : (Finset.univ : Finset κ).card ≤ N := by simpa only [Finset.card_univ] using hN
  obtain ⟨q, y, hNative, hYUpper⟩ := exists_marked_rod_terminal_escapes_gridMargin Finset.univ J T R normal own start height B
    N K M width a gap margin M.pos hCount hK (fun i _ => hT i) (fun i _ => hFat i) (fun i _ => hWidth i)
    hRodWidth hColumnRoom hEscapeRoom (fun i _ r hr hri => hCarrierSep i r hr hri)
    (fun i _ k _ hik => hTerminalSep hik)
  obtain ⟨level, hLo, hHi, hPhase, hEndPhase, hOutsideNative, hOutsideRod, hEndpoints⟩ :=
    PrivateCommonInterval.exists_common_interval Finset.univ J start height R normal N K M length bound gap margin
      hCount hK hLength (fun i _ => hNativeHeight i) hRodMovie lower upper phase hMovieRoom
  obtain ⟨spineY, hsLo, hsHi, hsNear, hsPhase, hsColumns, _, hsStems, hsSpine⟩ :=
    PrivateSpinePlacement.exists_spine_avoiding_complete_rods Finset.univ J q R normal B N K M width a gap margin
      M.pos hCount hK
      (fun r hr hn => hRodWidth r hr 2 (by rw [hn]; decide)) hSpineRoom
      (fun i hi r hr hn => hNative.shortClear i hi r hr 0 (by rw [hn]; decide))
      level length (leftEdge B margin) (rightEdge B margin) hOutsideRod
  refine ⟨q, y, level, spineY, ⟨hNative, hLo, hHi, hPhase, hEndPhase, ?_, hOutsideRod, hEndpoints,
    hsLo, hsHi, hsNear, hsPhase, ?_, ?_, hsSpine, M.pos, hN, hT, hFat, hWidth, hTerminalSep, hColumnRoom⟩, (fun i => hYUpper i (Finset.mem_univ _))⟩
  · intro i
    exact hOutsideNative i (Finset.mem_univ _)
  · intro i
    exact hsColumns i (Finset.mem_univ _)
  · intro i r hr
    exact hsStems i (Finset.mem_univ _) r hr

end ContinuousRectangleTilings.PrivateWrapper

end

/-! Actual clipped native rooms selected around bounded physical ports. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings









theorem nativeRoom_prism_eq {κ : Type} (room : κ → HalfOpenLatticeBox 3)
    (hOrder : ∀ i, (room i).lower 0 ≤ (room i).upper 0) (i : κ) :
    tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (nativeRoomBase room i) = room i := by
  have hc : (nativeRoomHeight room i : ℤ) = (room i).upper 0 - (room i).lower 0 :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hOrder i))
  apply HalfOpenLatticeBox.ext
  · funext j
    exact Fin.cases rfl (fun _ => rfl) j
  · funext j
    refine Fin.cases ?_ (fun _ => rfl) j
    change (room i).lower 0 + (nativeRoomHeight room i : ℤ) = (room i).upper 0
    omega

end ContinuousRectangleTilings

end

/-! The unchanged actual output of a cap/native producer is a legal old
inventory in a one-sided collar starting at the producer's literal face. -/

set_option autoImplicit false
set_option maxHeartbeats 5600000
noncomputable section

namespace ContinuousRectangleTilings









theorem ExteriorReceiver.sourceCollar_normal_phases
    {P : Finset (Box 3)} {M a K gap : ℕ} {R : HalfOpenLatticeBox 3}
    (X : ExteriorReceiver P M a K gap R) (height period : ℕ) (phase : ℤ)
    (hPeriod : period ∣ height)
    (hFace : (if X.reflected then R.lower 0 else R.upper 0) ≡ phase [ZMOD (period : ℤ)]) :
    X.sourceCollarStart height ≡ phase [ZMOD (period : ℤ)] ∧
      X.sourceCollarStart height + (height : ℤ) ≡ phase [ZMOD (period : ℤ)] := by
  have hZero : (height : ℤ) ≡ 0 [ZMOD (period : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hPeriod)
  cases hr : X.reflected <;> simp only [hr, Bool.false_eq_true, if_false, if_true] at hFace <;>
    simp only [ExteriorReceiver.sourceCollarStart, hr, Bool.false_eq_true, if_false, if_true]
  · exact ⟨hFace, by simpa only [add_zero] using hFace.add hZero⟩
  · exact ⟨by simpa only [sub_zero] using hFace.sub hZero,
      by simpa only [sub_add_cancel] using hFace⟩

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

/-! A box that covers or avoids a literal phase cap has an exact cap
readback using its own lateral enclosure. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



theorem phaseCap_slab_cover_or_avoid {A R : HalfOpenLatticeBox 3} (axis : Fin 3)
    (lo hi : ℤ)
    (hLower : lo ≤ R.lower axis ∨ R.lower axis = A.lower axis ∧ lo ≤ R.upper axis)
    (hUpper : R.upper axis ≤ hi ∨ R.upper axis = A.upper axis ∧ R.lower axis ≤ hi) :
    ((R.upper axis ≤ A.lower axis ∨ lo ≤ R.lower axis) ∨
      R.lower axis ≤ A.lower axis ∧ lo ≤ R.upper axis) ∧
    ((R.upper axis ≤ hi ∨ A.upper axis ≤ R.lower axis) ∨
      R.lower axis ≤ hi ∧ A.upper axis ≤ R.upper axis) := by
  exact ⟨hLower.imp Or.inr (fun h => ⟨h.1.le, h.2⟩),
    hUpper.imp Or.inl (fun h => ⟨h.2, h.1.ge⟩)⟩



end ContinuousRectangleTilings

end

/-! Restore whole cap contacts after the actual central normal intervals are enlarged to coarse cuts. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings





theorem RawWholeFingerGeometry.exists_coarsened_normal_rooms {κ : Type}
    {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
    {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
    (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
    (hNormalLoss : ∀ i, (physical i).lower 0 - (room i).lower 0 < (wholeFingerExpansion mesh capDepth : ℤ) ∧
      (room i).upper 0 - (physical i).upper 0 < (wholeFingerExpansion mesh capDepth : ℤ))
    (hPhysicalWidth : ∀ i, (physical i).upper 0 - (physical i).lower 0 ≤ (bound : ℤ))
    (hLo : ambient.lower 0 ≤ lo) (hHi : hi ≤ ambient.upper 0)
    (hCapLo : lo - ambient.lower 0 ≤ (capDepth : ℤ))
    (hCapHi : ambient.upper 0 - hi ≤ (capDepth : ℤ))
    (hLower : ∀ i, (physical i).lower 0 = ambient.lower 0 ∨
      ((2 * capDepth + 10 * (mesh : ℕ) : ℕ) : ℤ) ≤ (physical i).lower 0 - ambient.lower 0)
    (hUpper : ∀ i, (physical i).upper 0 = ambient.upper 0 ∨
      ((2 * capDepth + 10 * (mesh : ℕ) : ℕ) : ℤ) ≤ ambient.upper 0 - (physical i).upper 0)
    (hPeriod : normalPeriod ∣ (mesh : ℕ))
    (hLoPhase : lo ≡ phase [ZMOD (normalPeriod : ℤ)])
    (hHiPhase : hi ≡ phase [ZMOD (normalPeriod : ℤ)]) :
    ∃ (newRoom : κ → HalfOpenLatticeBox 3) (lower upper : κ → ℕ),
      RawWholeFingerGeometry mesh bound capDepth ambient physical newRoom lo hi phase normalPeriod ∧
      (∀ i, (physical i).lower 0 ≠ ambient.lower 0 → lo < (newRoom i).lower 0) ∧
      (∀ i, (physical i).upper 0 ≠ ambient.upper 0 → (newRoom i).upper 0 < hi) ∧
      ∀ i, lower i ≤ (hi - lo).toNat / (mesh : ℕ) ∧ upper i ≤ (hi - lo).toNat / (mesh : ℕ) ∧
        max lo ((newRoom i).lower 0) = regularIntervalCut lo (hi - lo).toNat mesh (lower i) ∧
        min hi ((newRoom i).upper 0) = regularIntervalCut lo (hi - lo).toNat mesh (upper i) := by
  classical
  obtain ⟨lower, upper, hInfo⟩ := G.exists_coarse_normal_cuts hNormalLoss hLo hHi hCapLo hCapHi
    hLower hUpper hPeriod hLoPhase hHiPhase
  let left (i) := regularIntervalCut lo (hi - lo).toNat mesh (lower i)
  let right (i) := regularIntervalCut lo (hi - lo).toNat mesh (upper i)
  have hL (i) : lo ≤ left i ∧ left i ≤ max lo ((room i).lower 0) := by
    obtain ⟨_, _, hAL, hLA, _⟩ := hInfo i
    exact ⟨hAL, hLA⟩
  have hR (i) : min hi ((room i).upper 0) ≤ right i ∧ right i ≤ hi := by
    obtain ⟨_, _, _, _, hBR, hRH, _⟩ := hInfo i
    exact ⟨hBR, hRH⟩
  have hW (i) : (mesh : ℤ) ≤ right i - left i := by
    obtain ⟨_, _, _, _, _, _, hW, _⟩ := hInfo i
    exact hW
  have hPL (i) : max lo ((room i).lower 0) - left i ≤ 3 * (mesh : ℤ) := by
    obtain ⟨_, _, _, _, _, _, _, hPL, _⟩ := hInfo i
    exact hPL
  have hPU (i) : right i - min hi ((room i).upper 0) ≤ 3 * (mesh : ℤ) := by
    obtain ⟨_, _, _, _, _, _, _, _, hPU, _⟩ := hInfo i
    exact hPU
  have hLP (i) : left i ≡ phase [ZMOD (normalPeriod : ℤ)] := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hLP, _⟩ := hInfo i
    exact hLP
  have hRP (i) : right i ≡ phase [ZMOD (normalPeriod : ℤ)] := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hRP, _⟩ := hInfo i
    exact hRP
  have hSL (i) : (physical i).lower 0 ≠ ambient.lower 0 → lo < left i := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hSL, _⟩ := hInfo i
    exact hSL
  have hSU (i) : (physical i).upper 0 ≠ ambient.upper 0 → right i < hi := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hSU⟩ := hInfo i
    exact hSU
  obtain ⟨hNew, hClip⟩ := G.coarsen_normal_rooms hNormalLoss hPhysicalWidth hLo hHi left right
    hL hR hW hPL hPU hLP hRP hSL hSU
  refine ⟨coarseWholeFingerRoom ambient physical room left right, lower, upper, hNew, ?_, ?_, ?_⟩
  · intro i hn
    simpa only [coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self, if_neg hn] using hSL i hn
  · intro i hn
    simpa only [coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self, if_neg hn] using hSU i hn
  · intro i
    exact ⟨(hInfo i).1, (hInfo i).2.1, (hClip i).1, (hClip i).2⟩

end ContinuousRectangleTilings

end

/-! Construct actual whole native rooms with late coarse normal cuts and an independent original period. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_coarseRawWholeFingerRooms_period {κ : Type} [Fintype κ]
    (ambient : HalfOpenLatticeBox 3) (physical : κ → HalfOpenLatticeBox 3)
    (mesh normalPeriod : ℕ+) (hPeriod : (normalPeriod : ℕ) ∣ (mesh : ℕ))
    (bound capDepth : ℕ) (lo hi phase : ℤ)
    (hAmbient : ∀ j, ((bound + mesh : ℕ) : ℤ) ≤ ambient.upper j - ambient.lower j)
    (hInside : ∀ i, (physical i).IsNestedIn ambient)
    (hPositive : ∀ i j, (physical i).lower j < (physical i).upper j)
    (hBound : ∀ i j, (physical i).upper j - (physical i).lower j ≤ (bound : ℤ))
    (hLower : ∀ i j, (physical i).lower j = ambient.lower j ∨
      ((2 * capDepth + 10 * (mesh : ℕ) : ℕ) : ℤ) ≤ (physical i).lower j - ambient.lower j)
    (hUpper : ∀ i j, (physical i).upper j = ambient.upper j ∨
      ((2 * capDepth + 10 * (mesh : ℕ) : ℕ) : ℤ) ≤ ambient.upper j - (physical i).upper j)
    (hLo : ambient.lower 0 ≤ lo) (hHi : hi ≤ ambient.upper 0)
    (hLoPhase : lo ≡ phase [ZMOD (normalPeriod : ℤ)]) (hHiPhase : hi ≡ phase [ZMOD (normalPeriod : ℤ)])
    (hCapLo : lo - ambient.lower 0 ≤ (capDepth : ℤ))
    (hCapHi : ambient.upper 0 - hi ≤ (capDepth : ℤ))
    (hSpan : 6 * (mesh : ℤ) ≤ hi - lo) :
    ∃ (room : κ → HalfOpenLatticeBox 3) (lower upper : κ → ℕ),
      RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod ∧
      (∀ i, (physical i).lower 0 ≠ ambient.lower 0 → lo < (room i).lower 0) ∧
      (∀ i, (physical i).upper 0 ≠ ambient.upper 0 → (room i).upper 0 < hi) ∧
      ∀ i, lower i ≤ (hi - lo).toNat / (mesh : ℕ) ∧ upper i ≤ (hi - lo).toNat / (mesh : ℕ) ∧
        max lo ((room i).lower 0) = regularIntervalCut lo (hi - lo).toNat mesh (lower i) ∧
        min hi ((room i).upper 0) = regularIntervalCut lo (hi - lo).toNat mesh (upper i) := by
  have hPeriodLe : (normalPeriod : ℕ) ≤ (mesh : ℕ) := Nat.le_of_dvd mesh.pos hPeriod
  have hLowerWeak (i j) : (physical i).lower j = ambient.lower j ∨
      (wholeFingerExpansion mesh capDepth : ℤ) ≤ (physical i).lower j - ambient.lower j := by
    rcases hLower i j with hc | hh
    · exact Or.inl hc
    · right
      dsimp only [wholeFingerExpansion]
      push_cast at hh ⊢
      omega
  have hUpperWeak (i j) : (physical i).upper j = ambient.upper j ∨
      (wholeFingerExpansion mesh capDepth : ℤ) ≤ ambient.upper j - (physical i).upper j := by
    rcases hUpper i j with hc | hh
    · exact Or.inl hc
    · right
      dsimp only [wholeFingerExpansion]
      push_cast at hh ⊢
      omega
  obtain ⟨oldRoom, _, _, hLoss, hGeometry⟩ := exists_rawWholeFingerRooms_period_strict_with_normal_bounds
    ambient physical mesh normalPeriod hPeriodLe bound capDepth lo hi phase hAmbient hInside hPositive hBound
    hLowerWeak hUpperWeak hLo hHi hLoPhase hHiPhase hCapLo hCapHi hSpan
  exact hGeometry.exists_coarsened_normal_rooms hLoss (fun i => hBound i 0) hLo hHi hCapLo hCapHi
    (fun i => hLower i 0) (fun i => hUpper i 0) hPeriod hLoPhase hHiPhase

end ContinuousRectangleTilings

end

/-! Actual selected whole-finger placements retain the final coarse-grid margin. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours PrivateColumnPlacement RodTerminalEscapes

theorem RawWholeFingerGeometry.exists_selectedPlacement_gridMargin {κ ι : Type} [Fintype κ]
    {ambient : HalfOpenLatticeBox 3} {physical room : κ → HalfOpenLatticeBox 3}
    {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {lo hi phase : ℤ}
    (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
    (J : Finset ι) (R : ι → HalfOpenLatticeBox 3) (normal : ι → Fin 3) (own : κ → ι)
    (N K gap margin length : ℕ)
    (hN : Fintype.card κ ≤ N) (hK : J.card ≤ K) (hLength : (mesh : ℕ) ∣ length)
    (hRodWidth : ∀ r ∈ J, ∀ j, j ≠ normal r → (R r).upper j - (R r).lower j ≤
      (wholeFingerWidth bound mesh capDepth : ℤ))
    (hColumnRoom : ∀ j : Fin 2,
      2 * (lookupWidth N (N + K) mesh (wholeFingerWidth bound mesh capDepth) mesh gap : ℤ) + mesh + 2 * margin ≤
        ambient.upper j.succ - ambient.lower j.succ)
    (hEscapeRoom : 2 * reach N mesh mesh mesh gap + mesh ≤ ambient.upper 2 - ambient.lower 2)
    (hSpineRoom : 2 * PrivateSpinePlacement.searchRadius N K mesh
      (wholeFingerWidth bound mesh capDepth) mesh gap + mesh + 2 * margin ≤ ambient.upper 2 - ambient.lower 2)
    (hRawCarrier : ∀ i r, r ∈ J → r ≠ own i →
      (physical i).SeparatedBy (R r)
        (radius N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin + gap +
          3 * (wholeFingerExpansion mesh capDepth : ℤ)))
    (hRawPair : Pairwise fun i k => (physical i).SeparatedBy (physical k)
      (2 * radius N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin + gap +
        6 * (wholeFingerExpansion mesh capDepth : ℤ)))
    (hMovieRoom : (PrivateCommonInterval.budget N K mesh length
      (wholeFingerWidth bound mesh capDepth) gap : ℤ) + mesh + 2 * margin ≤ hi - lo) :
    ∃ q y level spineY, PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
      (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse ambient) lo hi phase
      N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin length q y level spineY ∧
      ∀ i, y i + 2 * (mesh : ℤ) ≤ ambient.upper 2 := by
  classical
  have hOrder (i : κ) : (room i).lower 0 ≤ (room i).upper 0 := (G.inside i 0).2.1
  have hEq (i : κ) := nativeRoom_prism_eq room hOrder i
  have hCarrier (i : κ) (r : ι) (hr : r ∈ J) (hri : r ≠ own i) :
      (tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (nativeRoomBase room i)).SeparatedBy (R r)
        (radius N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin + gap) := by
    rw [hEq i]
    exact controlled_enclosure_avoids (physical i) (room i) (R r) (wholeFingerExpansion mesh capDepth)
      (radius N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin + gap)
      (G.expansion i) (by simpa only [add_comm, add_left_comm, add_assoc] using hRawCarrier i r hr hri)
  have hPair : Pairwise fun i k =>
      (tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (nativeRoomBase room i)).SeparatedBy
        (tailPrismBox (nativeRoomStart room k) (nativeRoomHeight room k) (nativeRoomBase room k))
        (2 * radius N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin + gap) := by
    intro i k hik
    rw [hEq i, hEq k]
    exact controlled_enclosures_separated (physical i) (physical k) (room i) (room k)
      (wholeFingerExpansion mesh capDepth)
      (2 * radius N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin + gap)
      (G.expansion i) (G.expansion k) (by simpa only [add_comm, add_left_comm, add_assoc] using hRawPair hik)
  have hHeight (i : κ) : nativeRoomHeight room i ≤ wholeFingerWidth bound mesh capDepth := by
    have hc : (nativeRoomHeight room i : ℤ) = (room i).upper 0 - (room i).lower 0 :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (hOrder i))
    have hh := G.width i 0
    exact Int.ofNat_le.mp (by omega)
  obtain ⟨q, y, level, spineY, hS, hMargin⟩ := PrivateWrapper.exists_selectedPlacement_gridMargin J (nativeRoomBase room) R normal own
    (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse ambient) lo hi phase
    N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin length (wholeFingerWidth bound mesh capDepth)
    hN hK hLength (fun i j => G.inside i j.succ) (fun i j => G.fat i j.succ)
    (fun i j => G.width i j.succ) hRodWidth hColumnRoom hEscapeRoom hSpineRoom hCarrier hPair hHeight
    (fun r hr hn => hRodWidth r hr 0 (Ne.symm hn)) hMovieRoom
  refine ⟨q, y, level, spineY, hS, ?_⟩
  intro i
  have hh := hMargin i
  change y i + (mesh : ℤ) + (mesh : ℤ) ≤ ambient.upper 2 at hh
  omega


end ContinuousRectangleTilings

end

/-! Uniform late geometric guards discover the actual whole source rooms,
regular normal cuts, private columns, escapes, and common spine. No guard
depends on a long rod's length in its own normal direction. -/

set_option autoImplicit false
set_option maxHeartbeats 5600000
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_rawNativeCollectorGeometry
    (mesh normalPeriod : ℕ+) (hPeriod : (normalPeriod : ℕ) ∣ (mesh : ℕ))
    (bound capDepth N K length : ℕ) (hLength : (mesh : ℕ) ∣ length) :
    ∃ guard width height : ℤ, 0 < guard ∧ 0 < width ∧ 0 < height ∧
    ∀ {κ ι : Type} [Fintype κ] (ambient : HalfOpenLatticeBox 3)
      (physical : κ → HalfOpenLatticeBox 3) (J : Finset ι)
      (R : ι → HalfOpenLatticeBox 3) (normal : ι → Fin 3) (own : κ → ι),
    Fintype.card κ ≤ N → J.card ≤ K →
    (∀ j, width ≤ ambient.upper j - ambient.lower j) →
    (∀ i, (physical i).IsNestedIn ambient) →
    (∀ i j, (physical i).lower j < (physical i).upper j) →
    (∀ i j, (physical i).upper j - (physical i).lower j ≤ (bound : ℤ)) →
    (∀ i j, (physical i).lower j = ambient.lower j ∨ guard ≤ (physical i).lower j - ambient.lower j) →
    (∀ i j, (physical i).upper j = ambient.upper j ∨ guard ≤ ambient.upper j - (physical i).upper j) →
    (∀ r ∈ J, ∀ j, j ≠ normal r → (R r).upper j - (R r).lower j ≤ (wholeFingerWidth bound mesh capDepth : ℤ)) →
    (∀ i r, r ∈ J → r ≠ own i → (physical i).SeparatedBy (R r) guard) →
    (Pairwise fun i k => (physical i).SeparatedBy (physical k) guard) →
    ∀ lo hi phase : ℤ, ambient.lower 0 ≤ lo → hi ≤ ambient.upper 0 →
    lo ≡ phase [ZMOD (normalPeriod : ℤ)] → hi ≡ phase [ZMOD (normalPeriod : ℤ)] →
    lo - ambient.lower 0 ≤ (capDepth : ℤ) → ambient.upper 0 - hi ≤ (capDepth : ℤ) →
    height ≤ hi - lo →
    ∃ (room : κ → HalfOpenLatticeBox 3) (lower upper : κ → ℕ)
      (q : κ → Site 2) (y : κ → ℤ) (level spineY : ℤ),
      RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod ∧
      PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
        (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse ambient) lo hi phase
        N K mesh (wholeFingerWidth bound mesh capDepth) mesh (3 * (mesh : ℕ) + 1) mesh length q y level spineY ∧
      (∀ i, y i + 2 * (mesh : ℤ) ≤ ambient.upper 2) ∧
      (∀ i, (physical i).lower 0 ≠ ambient.lower 0 → lo < (room i).lower 0) ∧
      (∀ i, (physical i).upper 0 ≠ ambient.upper 0 → (room i).upper 0 < hi) ∧
      (∀ i, lower i ≤ (hi - lo).toNat / (mesh : ℕ) ∧ upper i ≤ (hi - lo).toNat / (mesh : ℕ) ∧
        max lo ((room i).lower 0) = regularIntervalCut lo (hi - lo).toNat mesh (lower i) ∧
        min hi ((room i).upper 0) = regularIntervalCut lo (hi - lo).toNat mesh (upper i)) ∧
      (∀ j, (wholeFingerWidth bound mesh capDepth : ℤ) +
        2 * RodTerminalEscapes.radius N K mesh (wholeFingerWidth bound mesh capDepth) mesh (3 * (mesh : ℕ) + 1) mesh <
          (RodPrivateColumns.transverse ambient).upper j - (RodPrivateColumns.transverse ambient).lower j) ∧
      (∀ j, 2 * SparseDetours.reach (N + 1) 1
        (PrivateWrapper.selectedHullBound N K mesh (wholeFingerWidth bound mesh capDepth) mesh (3 * (mesh : ℕ) + 1) mesh) 1 0 + 1 ≤
          (RodPrivateColumns.transverse ambient).upper j - (RodPrivateColumns.transverse ambient).lower j) := by
  classical
  let gap := 3 * (mesh : ℕ) + 1
  let w := wholeFingerWidth bound mesh capDepth
  let expansion := wholeFingerExpansion mesh capDepth
  let radius := RodTerminalEscapes.radius N K mesh w mesh gap mesh
  let wall := ((2 * capDepth + 10 * (mesh : ℕ) : ℕ) : ℤ)
  let carrier := radius + (gap : ℤ) + 3 * (expansion : ℤ)
  let pair := 2 * radius + (gap : ℤ) + 6 * (expansion : ℤ)
  let guard := max 0 (max wall (max carrier pair)) + 1
  let column := 2 * (PrivateColumnPlacement.lookupWidth N (N + K) mesh w mesh gap : ℤ) + mesh + 2 * (mesh : ℤ)
  let escape := 2 * SparseDetours.reach N mesh mesh mesh gap + mesh
  let spine := 2 * PrivateSpinePlacement.searchRadius N K mesh w mesh gap + mesh + 2 * (mesh : ℤ)
  let lateral := (w : ℤ) + 2 * radius
  let backbone := 2 * SparseDetours.reach (N + 1) 1
    (PrivateWrapper.selectedHullBound N K mesh w mesh gap mesh) 1 0 + 1
  let width := max 0 (max ((bound + (mesh : ℕ) : ℕ) : ℤ)
    (max column (max escape (max spine (max lateral backbone))))) + 1
  let movie := (PrivateCommonInterval.budget N K mesh length w gap : ℤ) + mesh + 2 * (mesh : ℤ)
  let height := max 0 (max (6 * (mesh : ℤ)) movie) + 1
  have hGuard : 0 < guard ∧ wall ≤ guard ∧ carrier ≤ guard ∧ pair ≤ guard := by dsimp [guard]; omega
  have hWidth : 0 < width ∧ ((bound + (mesh : ℕ) : ℕ) : ℤ) ≤ width ∧ column ≤ width ∧
      escape ≤ width ∧ spine ≤ width ∧ lateral < width ∧ backbone ≤ width := by dsimp [width]; omega
  have hHeight : 0 < height ∧ 6 * (mesh : ℤ) ≤ height ∧ movie ≤ height := by dsimp [height]; omega
  refine ⟨guard, width, height, hGuard.1, hWidth.1, hHeight.1, ?_⟩
  intro κ ι _ ambient physical J R normal own hN hK hAmbient hInside hPositive hBound hLower hUpper
    hRodWidth hCarrier hPair lo hi phase hLo hHi hLoPhase hHiPhase hCapLo hCapHi hSpan
  obtain ⟨room, lower, upper, G, hStrictLo, hStrictHi, hCuts⟩ :=
    exists_coarseRawWholeFingerRooms_period ambient physical mesh normalPeriod hPeriod bound capDepth lo hi phase
      (fun j => hWidth.2.1.trans (hAmbient j)) hInside hPositive hBound
      (fun i j => (hLower i j).imp id (hGuard.2.1.trans))
      (fun i j => (hUpper i j).imp id (hGuard.2.1.trans))
      hLo hHi hLoPhase hHiPhase hCapLo hCapHi (hHeight.2.1.trans hSpan)
  obtain ⟨q, y, level, spineY, S, hYUpper⟩ := G.exists_selectedPlacement_gridMargin J R normal own N K gap mesh length
    hN hK hLength hRodWidth
    (fun j => hWidth.2.2.1.trans (hAmbient j.succ))
    (hWidth.2.2.2.1.trans (hAmbient 2))
    (hWidth.2.2.2.2.1.trans (hAmbient 2))
    (fun i r hr hri => (hCarrier i r hr hri).weaken_gap hGuard.2.2.1)
    (fun i k hik => (hPair hik).weaken_gap hGuard.2.2.2)
    (hHeight.2.2.trans hSpan)
  exact ⟨room, lower, upper, q, y, level, spineY, G, S, hYUpper, hStrictLo, hStrictHi, hCuts,
    (fun j => hWidth.2.2.2.2.2.1.trans_le (hAmbient j.succ)),
    (fun j => hWidth.2.2.2.2.2.2.trans (hAmbient j.succ))⟩

end ContinuousRectangleTilings

end

/-! A late collar height does not force an early native escape gap.
Choose the direction of its actual outlet after that height is known. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

namespace ContinuousRectangleTilings



theorem inwardProducerOrientation_range (lower upper start finish : ℤ) (height bound : ℕ)
    (hLower : lower < finish) (hUpper : start < upper)
    (hBound : finish - start ≤ (bound : ℤ))
    (hRoom : (bound : ℤ) + 2 * (height : ℤ) ≤ upper - lower) :
    let reflected := inwardProducerOrientation upper finish height
    lower ≤ (if reflected then start - height else finish) ∧
      (if reflected then start - height else finish) + (height : ℤ) ≤ upper := by
  classical
  dsimp only [inwardProducerOrientation]
  by_cases hh : upper < finish + (height : ℤ)
  · simp only [hh, decide_true, if_true]
    constructor <;> omega
  · simp only [hh, decide_false, Bool.false_eq_true, if_false]
    constructor <;> omega

theorem RawWholeFingerGeometry.native_outlet_orientation_range {κ : Type}
    {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
    {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
    (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
    (height : ℕ)
    (hRoom : (wholeFingerWidth bound mesh capDepth : ℤ) + 2 * (height : ℤ) ≤ hi - lo) :
    ∀ i,
      let reflected := inwardProducerOrientation hi ((room i).upper 0) height
      lo ≤ (if reflected then (room i).lower 0 - height else (room i).upper 0) ∧
        (if reflected then (room i).lower 0 - height else (room i).upper 0) + (height : ℤ) ≤ hi := by
  intro i
  have hInner := G.innerDepth i
  have hWidth := G.width i 0
  have hm : (0 : ℤ) < mesh := Int.natCast_pos.mpr mesh.pos
  have hMin := min_le_left hi ((room i).upper 0)
  have hMax := le_max_right lo ((room i).lower 0)
  apply inwardProducerOrientation_range lo hi ((room i).lower 0) ((room i).upper 0) height
    (wholeFingerWidth bound mesh capDepth)
  · omega
  · omega
  · exact hWidth
  · exact hRoom



end ContinuousRectangleTilings

end

/-! Actual producer faces determine the normal phase of their one-sided
collars. The native direction is chosen after the late collar height. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace ContinuousRectangleTilings

theorem RawWholeFingerGeometry.native_outlet_orientation_phase {κ : Type}
    {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
    {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
    (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
    (height : ℕ)
    (hRoom : (wholeFingerWidth bound mesh capDepth : ℤ) + 2 * (height : ℤ) ≤ hi - lo) (i : κ) :
    (if inwardProducerOrientation hi ((room i).upper 0) height
      then (room i).lower 0 else (room i).upper 0) ≡ phase [ZMOD (normalPeriod : ℤ)] := by
  have hRange := G.native_outlet_orientation_range height hRoom i
  have hh : (0 : ℤ) ≤ height := Int.natCast_nonneg _
  cases hr : inwardProducerOrientation hi ((room i).upper 0) height
  · simp only [hr, Bool.false_eq_true, if_false] at hRange ⊢
    have hUpper : (room i).upper 0 ≤ hi := by omega
    simpa only [min_eq_right hUpper] using G.innerUpper i
  · simp only [hr, if_true] at hRange ⊢
    have hLower : lo ≤ (room i).lower 0 := by omega
    simpa only [max_eq_right hLower] using G.innerLower i



end ContinuousRectangleTilings

end

/-! The mixed producers enter the second spine at their true normal
faces, in one common phase and within the original phase interval. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

theorem RawWholeFingerGeometry.fullNative_outputCollar_readback {κ : Type}
    {P : Finset (Box 3)} {M a K gap : ℕ}
    {mesh : ℕ+} {bound capDepth period : ℕ} {A : HalfOpenLatticeBox 3}
    {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
    (G : RawWholeFingerGeometry mesh bound capDepth A physical room lo hi phase period)
    (height : ℕ) (hHeight : period ∣ height)
    (hRoom : (wholeFingerWidth bound mesh capDepth : ℤ) + 2 * (height : ℤ) ≤ hi - lo)
    (i : κ) (E : HalfOpenLatticeBox 3) (hE : E.lower 0 = (room i).lower 0 ∧ E.upper 0 = (room i).upper 0)
    (X : ExteriorReceiver P M a K gap E)
    (hRef : X.reflected = inwardProducerOrientation hi ((room i).upper 0) height) :
    lo ≤ X.sourceCollarStart height ∧ X.sourceCollarStart height + (height : ℤ) ≤ hi ∧
    X.sourceCollarStart height ≡ phase [ZMOD (period : ℤ)] ∧
    X.sourceCollarStart height + (height : ℤ) ≡ phase [ZMOD (period : ℤ)] := by
  have hRange := G.native_outlet_orientation_range height hRoom i
  obtain ⟨hl, hu⟩ : lo ≤ X.sourceCollarStart height ∧ X.sourceCollarStart height + (height : ℤ) ≤ hi := by
    simpa only [ExteriorReceiver.sourceCollarStart, hRef, hE.1, hE.2] using hRange
  exact ⟨hl, hu, X.sourceCollar_normal_phases height period phase hHeight
    (by simpa only [hRef, hE.1, hE.2] using G.native_outlet_orientation_phase height hRoom i)⟩



end ContinuousRectangleTilings

end

/-! The original phase cuts either meet the walls or leave full positive
caps. A full native enclosure covers either cap it enters. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000

namespace ContinuousRectangleTilings



theorem RawWholeFingerGeometry.fullNative_capShape {κ : Type} {mesh bound capDepth period : ℕ}
    {A : HalfOpenLatticeBox 3} {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
    (G : RawWholeFingerGeometry mesh bound capDepth A physical room lo hi phase period)
    (E : κ → HalfOpenLatticeBox 3)
    (hEnd : ∀ i, (E i).lower 0 = (room i).lower 0 ∧ (E i).upper 0 = (room i).upper 0) :
    ∀ i,
      (((E i).upper 0 ≤ A.lower 0 ∨ lo ≤ (E i).lower 0) ∨
        (E i).lower 0 ≤ A.lower 0 ∧ lo ≤ (E i).upper 0) ∧
      (((E i).upper 0 ≤ hi ∨ A.upper 0 ≤ (E i).lower 0) ∨
        (E i).lower 0 ≤ hi ∧ A.upper 0 ≤ (E i).upper 0) := by
  intro i
  have hp := G.contains i 0
  have hA := G.inside i 0
  have hD := G.innerDepth i
  have hD' := (Int.natCast_nonneg mesh).trans hD
  have hl := le_max_left lo ((room i).lower 0)
  have hr := min_le_right hi ((room i).upper 0)
  have hmu := min_le_left hi ((room i).upper 0)
  have hml := le_max_right lo ((room i).lower 0)
  rw [(hEnd i).1, (hEnd i).2]
  apply phaseCap_slab_cover_or_avoid 0 lo hi
  · by_cases h : lo ≤ (room i).lower 0
    · exact Or.inl h
    · have he := ((G.lowerCap i).mp (lt_of_not_ge h)).1
      exact Or.inr ⟨by omega, by omega⟩
  · by_cases h : (room i).upper 0 ≤ hi
    · exact Or.inl h
    · have he := ((G.upperCap i).mp (lt_of_not_ge h)).1
      exact Or.inr ⟨by omega, by omega⟩

end ContinuousRectangleTilings

/-! Read the selected native enclosures and their literal packet faces. -/

set_option autoImplicit false
set_option maxHeartbeats 9200000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours



theorem TwoAxisCondition.exists_projectedNativeStages_three_p2mProof_b84961bac0d2 {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∀ physicalBound : ℕ, ∃ nativeK nativeFat nativeClear : ℕ, 0 < nativeFat ∧ 0 < nativeClear ∧
    ∀ (fine : ℕ+) (capK capFat gap rodBound capDepth N K rim collarHeight : ℕ),
      nativeClear ≤ gap → a * (M : ℕ) + gap ≤ collarHeight → (M : ℕ) ∣ collarHeight →
      2 * (fine : ℕ) ≤ rim →
    let scale := projectedSpineEarlyScales M fine a nativeK capK nativeFat capFat gap physicalBound rodBound capDepth N K
    let side := 2 * (a * (M : ℕ) + gap) + 2 * gap + nativeK * (a * (M : ℕ) + (M : ℕ) + gap)
    ∃ guard width height : ℤ, 0 < guard ∧ 0 < width ∧ 0 < height ∧
    ∀ {κ ι : Type} [Fintype κ] (A : HalfOpenLatticeBox 3) (B : HalfOpenLatticeBox 2)
      (raw : κ → HalfOpenLatticeBox 3) (J : Finset ι)
      (foreign : ι → HalfOpenLatticeBox 3) (normal : ι → Fin 3) (own : κ → ι)
      (lo hi phase : ℤ) (grid : Site 3),
    Fintype.card κ ≤ N → J.card ≤ K →
    (∀ j, width ≤ A.upper j - A.lower j) →
    (∀ i, (raw i).IsNestedIn A) →
    (∀ i j, (minimum : ℤ) ≤ (raw i).upper j - (raw i).lower j ∧
      (raw i).upper j - (raw i).lower j ≤ (physicalBound : ℤ)) →
    (∀ i j, ((raw i).lower j = A.lower j ∨ guard ≤ (raw i).lower j - A.lower j) ∧
      ((raw i).upper j = A.upper j ∨ guard ≤ A.upper j - (raw i).upper j)) →
    (∀ r ∈ J, ∀ j, j ≠ normal r → (foreign r).upper j - (foreign r).lower j ≤ (rodBound : ℤ)) →
    (∀ i r, r ∈ J → r ≠ own i → (raw i).SeparatedBy (foreign r) guard) →
    (Pairwise fun i j => (raw i).SeparatedBy (raw j) guard) →
    A.lower 0 ≤ lo → hi ≤ A.upper 0 → lo ≡ phase [ZMOD (M : ℤ)] → hi ≡ phase [ZMOD (M : ℤ)] →
    lo - A.lower 0 ≤ (capDepth : ℤ) → A.upper 0 - hi ≤ (capDepth : ℤ) → height ≤ hi - lo →
    (∀ j, B.lower j - A.lower j.succ ≤ ((2 * (fine : ℕ) : ℕ) : ℤ) ∧
      A.upper j.succ - B.upper j ≤ ((2 * (fine : ℕ) : ℕ) : ℤ)) →
    Nonempty (ProjectedNativeStage P M fine a nativeK gap collarHeight side rim A B raw lo hi phase grid scale.nativeReach) := by
  obtain ⟨D, hD, init⟩ := hP.exists_realizedNativePhaseOutlets_three
  refine ⟨D, hD, fun M hM hD => ?_⟩
  obtain ⟨minimum, hMinimum, init⟩ := init M hM hD
  refine ⟨minimum, hMinimum, fun a ha haM physicalBound => ?_⟩
  obtain ⟨nativeK, nativeFat, nativeClear, hFat, hClear, select⟩ := init a ha haM physicalBound
  refine ⟨nativeK, nativeFat, nativeClear, hFat, hClear, ?_⟩
  intro fine capK capFat gap rodBound capDepth N K rim collarHeight hGap hOut hOutPeriod hRim S side
  let s := S.firstMesh
  let width1 := wholeFingerWidth physicalBound s capDepth
  let exp : ℤ := 3 * (wholeFingerExpansion s capDepth : ℤ) +
    RodTerminalEscapes.radius N K s width1 s (3 * (s : ℕ) + 1) s
  have hExp : S.nativeReach = exp + ((S.nativePad + (fine : ℕ) : ℕ) : ℤ) := rfl
  obtain ⟨g, w, h, hg, hw, hh, geom⟩ :=
    exists_rawNativeCollectorGeometry s M S.firstPeriod physicalBound capDepth N K s (dvd_refl _)
  let guard := max g (S.nativeReach + (rim : ℤ))
  let width := max w (max ((physicalBound : ℤ) + 2 * exp + 1)
    ((physicalBound : ℤ) + 2 * S.nativeReach + 1))
  let height := max h ((width1 : ℤ) + 2 * (collarHeight : ℤ))
  refine ⟨guard, width, height, hg.trans_le (le_max_left _ _), hw.trans_le (le_max_left _ _),
    hh.trans_le (le_max_left _ _), ?_⟩
  intro κ ι _ A B raw J foreign normal own lo hi phase grid hN hK hWidth hRaw hRawWidth hWall hRod hForeign hPair
    hLo hHi hLoPh hHiPh hCapL hCapR hHeight hB
  have hG : g ≤ guard := le_max_left _ _
  have hW (i : κ) (j : Fin 3) : (raw i).lower j < (raw i).upper j := by
    have hp : (0 : ℤ) < minimum := Int.natCast_pos.mpr hMinimum
    have he := (hRawWidth i j).1
    omega
  obtain ⟨room, _, _, q, y, level, spineY, G, S₁, hY, _, _, _, _, _⟩ :=
    geom A raw J foreign normal own hN hK (fun j => (le_max_left _ _).trans (hWidth j))
      hRaw hW (fun i j => (hRawWidth i j).2)
      (fun i j => (hWall i j).1.imp_right (hG.trans ·))
      (fun i j => (hWall i j).2.imp_right (hG.trans ·))
      (fun r hr j hj => (hRod r hr j hj).trans (Int.ofNat_le.mpr S.firstRods))
      (fun i r hr hn => (hForeign i r hr hn).weaken_gap hG)
      (fun i j hij => (hPair hij).weaken_gap hG)
      lo hi phase hLo hHi hLoPh hHiPh hCapL hCapR ((le_max_left _ _).trans hHeight)
  let ref := fun i => inwardProducerOrientation hi ((room i).upper 0) collarHeight
  have hTilt : nativeClear ≤ (s : ℕ) := hGap.trans S.firstGap
  obtain ⟨E, window, X, hNest, hEnd, hGrow, hWide, hGrid, hFrame, hTile⟩ :=
    select gap collarHeight (2 * (fine : ℕ)) hGap hOut s S.firstFat hTilt S.firstDepth G S₁
      (by omega) le_rfl hY hRawWidth B grid fine S.nativePad rim ref fine.pos S.nativePadFine hRim
      S.nativePadFrame S.nativePadFat hB S.nativePadClearance
      (fun j _ => by
        have hw := (le_max_left ((physicalBound : ℤ) + 2 * exp + 1) _).trans
          ((le_max_right w _).trans (hWidth j))
        exact lt_of_lt_of_le (lt_add_one _) hw)
      (fun i j _ => by
        rw [← hExp]
        exact ⟨(hWall i j).1.imp_right ((le_max_right _ _).trans ·),
          (hWall i j).2.imp_right ((le_max_right _ _).trans ·)⟩)
  have hSize (i : κ) (j : Fin 2) :
      ((3 * (fine : ℕ) : ℕ) : ℤ) ≤ (E i).upper j.succ - (E i).lower j.succ := by
    have hh := hWide i j
    change ((side + 2 * (2 * (fine : ℕ)) : ℕ) : ℤ) ≤ _ at hh
    push_cast at hh ⊢
    have hs : (0 : ℤ) ≤ side := Int.natCast_nonneg _
    have hf : (0 : ℤ) ≤ (fine : ℤ) := Int.natCast_nonneg _
    omega
  have hNarrow (i : κ) (j : Fin 2) :
      (E i).upper j.succ - (E i).lower j.succ < A.upper j.succ - A.lower j.succ := by
    have he := hGrow i j.succ
    have hw := (le_max_right ((physicalBound : ℤ) + 2 * exp + 1) _).trans
      ((le_max_right w _).trans (hWidth j.succ))
    have hh := (hRawWidth i j.succ).2
    rw [← hExp] at he
    omega
  have hIn (i : κ) : TwoNonspanningCoordinates (tailLatticeBox A) (tailLatticeBox (E i)) := by
    refine ⟨0, 1, by decide, ?_, ?_⟩
    · have ht := hNarrow i 0
      change A.lower ((0 : Fin 2).succ) < (E i).lower ((0 : Fin 2).succ) ∨
        (E i).upper ((0 : Fin 2).succ) < A.upper ((0 : Fin 2).succ)
      omega
    · have ht := hNarrow i 1
      change A.lower ((1 : Fin 2).succ) < (E i).lower ((1 : Fin 2).succ) ∨
        (E i).upper ((1 : Fin 2).succ) < A.upper ((1 : Fin 2).succ)
      omega
  exact ⟨⟨E, window, X, hNest, hGrow,
    G.fullNative_capShape E hEnd,
    (fun i => by
      rw [(hEnd i).1, (hEnd i).2]
      exact ⟨by have hh := G.innerDepth i; omega, G.innerLower i, G.innerUpper i⟩),
    (fun i j => ⟨hSize i j, ⟨(hGrid i j).1, (hGrid i j).2.1⟩, (hGrid i j).2.2⟩),
    hIn, hFrame, (fun i => ⟨(hTile i).1, (hTile i).2.2.1⟩),
    (fun i => G.fullNative_outputCollar_readback collarHeight hOutPeriod
      ((le_max_right _ _).trans hHeight) i (E i) (hEnd i) (X i) (hTile i).2.1),
    (fun i => (hTile i).2.2.2)⟩⟩

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_projectedNativeStages_three_p2mProof_b84961bac0d2 := @ContinuousRectangleTilings.TwoAxisCondition.exists_projectedNativeStages_three_p2mProof_b84961bac0d2
