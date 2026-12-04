-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_selectedHeterogeneousBoundaryProducerWindows
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:48:57.652965+00:00
-- url     : https://prove2.me/submissions/71a27de6-c139-4520-99dc-e047e05a3af3

import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_de.hex_18.Def_RectangleTilingsPrivateWrapper
import Definitions.hex_3b.hex_b0.Def_RectangleTilingsMarkedNativeEscapes
import Definitions.hex_4f.hex_c3.Def_RectangleTilingsTerminalEscapeConnectivity
import Definitions.hex_d5.hex_51.Def_RectangleTilingsTerminalEscapePartition
import Definitions.hex_bd.hex_60.Def_RectangleTilingsPrivateWrapperPlacement
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_29.hex_0e.Def_RectangleTilingsPrivateColumnDeparture
import Definitions.hex_ff.hex_74.Def_RectangleTilingsPhaseWrapperRestore
import Definitions.hex_75.hex_52.Def_RectangleTilingsPhaseStationaryCells
import Definitions.hex_20.hex_f5.Def_RectangleTilingsSelectedWrapperPhaseSlices
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_3b.hex_fd.Def_RectangleTilingsWholeFingerPositiveOutlets
import Definitions.hex_bc.hex_ab.Def_RectangleTilingsPrivateCollectorInventories
import Definitions.hex_7a.hex_bd.Def_RectangleTilingsFinitePhysicalWindowOutlet
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_32.hex_1c.Def_RectangleTilingsNativeCapAnnulus
import Definitions.hex_b9.hex_67.Def_RectangleTilingsTerminalEscapes
import Definitions.hex_67.hex_c8.Def_RectangleTilingsNativeRegularEndpoints
import Definitions.hex_dc.hex_02.Def_RectangleTilingsProducerWindowGeometry
import Definitions.hex_52.hex_da.Def_RectangleTilingsProducerCollarInventory
import Definitions.hex_d8.hex_ee.Def_RectangleTilingsPrivateSpinePlacement
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_70.hex_6a.Def_RectangleTilingsPrivateColumnPlacement
import Definitions.hex_9f.hex_b5.Def_RectangleTilingsRodPrivateColumns
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_de.hex_c3.Def_RectangleTilingsRodTerminalEscapes
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_1c.hex_30.Def_RectangleTilingsPrivateColumnComb
import Definitions.hex_65.hex_62.Def_RectangleTilingsPrivateCommonInterval
import Definitions.hex_7d.hex_7c.Def_RectangleTilingsRegularGrid
import Definitions.hex_a2.hex_76.Def_RectangleTilingsCombPlacement
import Theorems.hex_e6.hex_56.Thm_ContinuousRectangleTilings_TerminalEscapes_exists_escape_with_upper_period_margin
import Theorems.hex_02.hex_11.Thm_ContinuousRectangleTilings_PrivateCommonInterval_exists_common_interval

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















theorem common_band (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) :
    ∀ k, (piece a T q y k).lower 1 ≤ y ∧ y + a ≤ (piece a T q y k).upper 1 := by
  intro k
  fin_cases k
  · exact ⟨min_le_right _ _, le_max_right _ _⟩
  · exact ⟨le_rfl, le_rfl⟩
  · change min (q 1) y ≤ y ∧ y + a ≤ max (q 1) y + a
    have hm := le_max_right (q 1) y
    exact ⟨min_le_right _ _, by omega⟩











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

/-! Actual lattice paths inside the three-box terminal escape. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace ContinuousRectangleTilings.TerminalEscapes







theorem piece_subset_cells (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) (k : Fin 3) :
    (piece a T q y k).finsetCells ⊆ cells a T q y := by
  intro u hu
  exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hu⟩







end ContinuousRectangleTilings.TerminalEscapes

end

/-!
# A private disjoint chart retaining the literal terminal room

The source and target legs are each split into their original core and
two extensions. The seventh primitive is the actual intervening bridge.
Empty extensions can subsequently be omitted. No remote endpoint plane
is propagated through the terminal room.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings.TerminalEscapePartition

open TerminalEscapes SparseDetours





theorem verticalPart_cover (left right lower coreLower coreUpper upper : ℤ)
    (hLo : lower ≤ coreLower) (hCore : coreLower ≤ coreUpper) (hHi : coreUpper ≤ upper) :
    Finset.univ.biUnion (fun k => (verticalPart left right lower coreLower coreUpper upper k).finsetCells) =
      (rectangle left right lower upper).finsetCells := by
  ext u
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h
    have hx := ((verticalPart left right lower coreLower coreUpper upper k).mem_finsetCells_iff u).mp hk 0
    have hy := ((verticalPart left right lower coreLower coreUpper upper k).mem_finsetCells_iff u).mp hk 1
    rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    intro j
    fin_cases j
    · fin_cases k <;> exact hx
    · change lower ≤ u 1 ∧ u 1 < upper
      fin_cases k <;> dsimp [verticalPart, rectangle] at hy <;> omega
  · intro h
    have hx := ((rectangle left right lower upper).mem_finsetCells_iff u).mp h 0
    have hy := ((rectangle left right lower upper).mem_finsetCells_iff u).mp h 1
    change lower ≤ u 1 ∧ u 1 < upper at hy
    by_cases hl : u 1 < coreLower
    · refine Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, ?_⟩
      rw [HalfOpenLatticeBox.mem_finsetCells_iff]
      intro j
      fin_cases j
      · exact hx
      · change lower ≤ u 1 ∧ u 1 < coreLower
        exact ⟨hy.1, hl⟩
    by_cases hh : u 1 < coreUpper
    · refine Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, ?_⟩
      rw [HalfOpenLatticeBox.mem_finsetCells_iff]
      intro j
      fin_cases j
      · exact hx
      · change coreLower ≤ u 1 ∧ u 1 < coreUpper
        exact ⟨by omega, hh⟩
    · refine Finset.mem_biUnion.mpr ⟨2, Finset.mem_univ _, ?_⟩
      rw [HalfOpenLatticeBox.mem_finsetCells_iff]
      intro j
      fin_cases j
      · exact hx
      · change coreUpper ≤ u 1 ∧ u 1 < upper
        exact ⟨by omega, hy.2⟩

















theorem sourcePart_cover (a : ℕ) (T : HalfOpenLatticeBox 2) (y : ℤ) (hT : T.lower 1 ≤ T.upper 1) :
    Finset.univ.biUnion (fun k => (sourcePart a T y k).finsetCells) = (sourceLeg a T y).finsetCells :=
  verticalPart_cover _ _ _ _ _ _ (min_le_left _ _) hT (le_max_left _ _)

theorem targetPart_cover (a : ℕ) (q : Site 2) (y : ℤ) :
    Finset.univ.biUnion (fun k => (targetPart a q y k).finsetCells) =
      (CombPlacement.branch a (q 0) (q 1) y).finsetCells := by
  have he := verticalPart_cover (q 0) (q 0 + a) (min (q 1) y) (q 1) (q 1 + a)
    (max (q 1 + a) (y + a)) (min_le_left _ _) (by omega) (le_max_left _ _)
  have hBox : rectangle (q 0) (q 0 + a) (min (q 1) y) (max (q 1 + a) (y + a)) =
      CombPlacement.branch a (q 0) (q 1) y := by
    apply HalfOpenLatticeBox.ext <;> funext j <;> fin_cases j
    · rfl
    · rfl
    · rfl
    · exact max_add_add_right _ _ _
  rw [hBox] at he
  exact he




theorem bridge_legs_corridor_cover (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hTX : T.lower 0 ≤ T.upper 0)
    (hX : T.upper 0 ≤ q 0 ∨ q 0 + (a : ℤ) ≤ T.lower 0) :
    ((sourceLeg a T y).finsetCells ∪ (CombPlacement.branch a (q 0) (q 1) y).finsetCells) ∪
      (corridor a T q y).finsetCells = cells a T q y := by
  have hSource (u : Site 2) (hx : T.lower 0 ≤ u 0 ∧ u 0 < T.upper 0)
      (hy : y ≤ u 1 ∧ u 1 < y + a) : u ∈ (sourceLeg a T y).finsetCells := by
    rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    intro j
    fin_cases j
    · exact hx
    · have hb := common_band a T q y 0
      change min (T.lower 1) y ≤ u 1 ∧ u 1 < max (T.upper 1) (y + a)
      exact ⟨hb.1.trans hy.1, hy.2.trans_le hb.2⟩
  have hTarget (u : Site 2) (hx : q 0 ≤ u 0 ∧ u 0 < q 0 + a)
      (hy : y ≤ u 1 ∧ u 1 < y + a) : u ∈ (CombPlacement.branch a (q 0) (q 1) y).finsetCells := by
    rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    intro j
    fin_cases j
    · exact hx
    · have hb := common_band a T q y 2
      exact ⟨hb.1.trans hy.1, hy.2.trans_le hb.2⟩
  have hCorr (u : Site 2) (hx : if T.upper 0 ≤ q 0 then T.upper 0 ≤ u 0 ∧ u 0 < q 0
      else q 0 + a ≤ u 0 ∧ u 0 < T.lower 0) (hy : y ≤ u 1 ∧ u 1 < y + a) :
      u ∈ (corridor a T q y).finsetCells := by
    rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    intro j
    by_cases hb : T.upper 0 ≤ q 0
    · simp only [if_pos hb] at hx
      fin_cases j
      · simpa only [corridor, if_pos hb, rectangle, Matrix.cons_val_zero] using hx
      · simpa only [corridor, if_pos hb, rectangle, Matrix.cons_val_one] using hy
    · simp only [if_neg hb] at hx
      fin_cases j
      · simpa only [corridor, if_neg hb, rectangle, Matrix.cons_val_zero] using hx
      · simpa only [corridor, if_neg hb, rectangle, Matrix.cons_val_one] using hy
  ext u
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact piece_subset_cells a T q y 0 h
      · exact piece_subset_cells a T q y 2 h
    · have hx := (((corridor a T q y).mem_finsetCells_iff u).mp h) 0
      have hy := (((corridor a T q y).mem_finsetCells_iff u).mp h) 1
      refine piece_subset_cells a T q y 1 ?_
      rw [HalfOpenLatticeBox.mem_finsetCells_iff]
      intro j
      by_cases hb : T.upper 0 ≤ q 0
      · simp only [corridor, if_pos hb, rectangle, Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
        fin_cases j
        · change min (T.lower 0) (q 0) ≤ u 0 ∧ u 0 < max (T.upper 0) (q 0 + a)
          have hl := min_le_left (T.lower 0) (q 0)
          have hh := le_max_right (T.upper 0) (q 0 + a)
          omega
        · exact hy
      · simp only [corridor, if_neg hb, rectangle, Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
        fin_cases j
        · change min (T.lower 0) (q 0) ≤ u 0 ∧ u 0 < max (T.upper 0) (q 0 + a)
          have hl := min_le_right (T.lower 0) (q 0)
          have hh := le_max_left (T.upper 0) (q 0 + a)
          omega
        · exact hy
  · intro hu
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hu
    fin_cases k
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hk)
    · have hx := (((piece a T q y 1).mem_finsetCells_iff u).mp hk) 0
      have hy := (((piece a T q y 1).mem_finsetCells_iff u).mp hk) 1
      change min (T.lower 0) (q 0) ≤ u 0 ∧ u 0 < max (T.upper 0) (q 0 + a) at hx
      change y ≤ u 1 ∧ u 1 < y + a at hy
      by_cases hb : T.upper 0 ≤ q 0
      · rw [min_eq_left (hTX.trans hb), max_eq_right (by omega)] at hx
        by_cases hs : u 0 < T.upper 0
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hSource u ⟨hx.1, hs⟩ hy))
        by_cases hc : u 0 < q 0
        · exact Finset.mem_union_right _ (hCorr u (by simpa only [if_pos hb] using (show T.upper 0 ≤ u 0 ∧ u 0 < q 0 by omega)) hy)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hTarget u ⟨by omega, hx.2⟩ hy))
      · have hr : q 0 + (a : ℤ) ≤ T.lower 0 := hX.resolve_left hb
        rw [min_eq_right (by omega), max_eq_left (hr.trans hTX)] at hx
        by_cases hs : u 0 < q 0 + a
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hTarget u ⟨hx.1, hs⟩ hy))
        by_cases hc : u 0 < T.lower 0
        · exact Finset.mem_union_right _ (hCorr u (by simpa only [if_neg hb] using (show q 0 + a ≤ u 0 ∧ u 0 < T.lower 0 by omega)) hy)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hSource u ⟨by omega, hx.2⟩ hy))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hk)

theorem primitive_cover (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hT : ∀ j, T.lower j ≤ T.upper j)
    (hX : T.upper 0 ≤ q 0 ∨ q 0 + (a : ℤ) ≤ T.lower 0) :
    Finset.univ.biUnion (fun i => (primitive a T q y i).finsetCells) = cells a T q y := by
  have hSource (u : Site 2) : (∃ k, u ∈ (sourcePart a T y k).finsetCells) ↔ u ∈ (sourceLeg a T y).finsetCells := by
    rw [← sourcePart_cover a T y (hT 1)]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  have hTarget (u : Site 2) : (∃ k, u ∈ (targetPart a q y k).finsetCells) ↔
      u ∈ (CombPlacement.branch a (q 0) (q 1) y).finsetCells := by
    rw [← targetPart_cover a q y]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  rw [← bridge_legs_corridor_cover a T q y (hT 0) hX]
  ext u
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
    cases i with
    | inl i => exact Finset.mem_union_left _ (Finset.mem_union_left _ ((hSource u).mp ⟨i, hi⟩))
    | inr i =>
      cases i with
      | inl i => exact Finset.mem_union_left _ (Finset.mem_union_right _ ((hTarget u).mp ⟨i, hi⟩))
      | inr i => exact Finset.mem_union_right _ hi
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨i, hi⟩ := (hSource u).mpr h
        exact Finset.mem_biUnion.mpr ⟨.inl i, Finset.mem_univ _, hi⟩
      · obtain ⟨i, hi⟩ := (hTarget u).mpr h
        exact Finset.mem_biUnion.mpr ⟨.inr (.inl i), Finset.mem_univ _, hi⟩
    · exact Finset.mem_biUnion.mpr ⟨.inr (.inr ()), Finset.mem_univ _, h⟩











theorem live_cover (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hT : ∀ j, T.lower j ≤ T.upper j)
    (hX : T.upper 0 ≤ q 0 ∨ q 0 + (a : ℤ) ≤ T.lower 0) :
    (live a T q y).biUnion (fun i => (primitive a T q y i).finsetCells) = cells a T q y := by
  rw [← primitive_cover a T q y hT hX]
  ext u
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
    refine Finset.mem_biUnion.mpr ⟨i, (mem_live _ _ _ _ _).mpr ?_, hi⟩
    intro j
    have hh := (((primitive a T q y i).mem_finsetCells_iff u).mp hi) j
    exact hh.1.trans_lt hh.2



end ContinuousRectangleTilings.TerminalEscapePartition

end

/-!
# The disjoint collective physical wrapper

Local escapes retain their terminal cells and omit their private Q cell.
The omitted cell is contained in the actual long normal column. One whole
common spine and its straight branches join all those columns.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes TerminalEscapePartition SparseDetours









theorem columnHeight_cast {κ : Type} (start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (i : κ) :
    (columnHeight start height level length i : ℤ) =
      columnFinish start height level length i - columnStart start level i := by
  apply Int.toNat_of_nonneg
  have hLow := min_le_left (start i) level
  have hHigh := le_max_left (start i + height i) (level + length)
  dsimp [columnFinish, columnStart]
  omega

theorem column_contains_native {κ : Type} (start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (i : κ) :
    columnStart start level i ≤ start i ∧ start i + (height i : ℤ) ≤
      columnStart start level i + columnHeight start height level length i := by
  rw [columnHeight_cast]
  exact ⟨min_le_left _ _, by have hh := le_max_left (start i + height i) (level + length); dsimp [columnFinish]; omega⟩



















theorem local_cell_subset {κ : Type} (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (left right s : ℤ)
    (hOrdered : ∀ i j, (T i).lower j ≤ (T i).upper j)
    (hX : ∀ i, (T i).upper 0 ≤ q i 0 ∨ q i 0 + (a : ℤ) ≤ (T i).lower 0)
    (p : LocalSlot a T q y) :
    (cell a T q y start height level length left right s (.inl p)).finsetCells ⊆ localArena a T q y start height p.1 := by
  intro z hz
  change z ∈ (tailPrismBox (start p.1) (height p.1) (primitive a (T p.1) (q p.1) (y p.1) p.2.val)).finsetCells at hz
  rw [← tailPrismCells_box] at hz
  obtain ⟨hl, hu, hp⟩ := (mem_tailPrismCells _ _ _ z).mp hz
  apply (mem_tailPrismCells _ _ _ z).mpr
  refine ⟨hl, hu, ?_⟩
  rw [← primitive_cover a (T p.1) (q p.1) (y p.1) (hOrdered p.1) (hX p.1)]
  exact Finset.mem_biUnion.mpr ⟨p.2.val, Finset.mem_univ _, hp⟩

theorem native_q_subset_column {κ : Type} (a : ℕ) (q : κ → Site 2) (start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right s : ℤ) (i : κ) :
    (tailPrismBox (start i) (height i) (square a (q i))).finsetCells ⊆
      (coreCell a q start height level length left right s (.inl i)).finsetCells := by
  intro z hz
  rw [← tailPrismCells_box] at hz
  obtain ⟨hl, hu, hp⟩ := (mem_tailPrismCells _ _ _ z).mp hz
  change z ∈ (tailPrismBox (columnStart start level i) (columnHeight start height level length i) (square a (q i))).finsetCells
  rw [← tailPrismCells_box]
  apply (mem_tailPrismCells _ _ _ z).mpr
  have hh := column_contains_native start height level length i
  exact ⟨hh.1.trans hl, hu.trans_le hh.2, hp⟩

theorem core_subset_arena {κ : Type} [Fintype κ] (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (left right s : ℤ) :
    coreArena a q start height level length left right s ⊆ arena a T q y start height level length left right s := by
  intro z hz
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hz
  exact Finset.mem_biUnion.mpr ⟨.inr i, Finset.mem_univ _, hi⟩

theorem local_subset_arena {κ : Type} [Fintype κ] (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (left right s : ℤ)
    (hOrdered : ∀ i j, (T i).lower j ≤ (T i).upper j)
    (hX : ∀ i, (T i).upper 0 ≤ q i 0 ∨ q i 0 + (a : ℤ) ≤ (T i).lower 0) (i : κ) :
    localArena a T q y start height i ⊆ arena a T q y start height level length left right s := by
  classical
  intro z hz
  obtain ⟨hl, hu, hp⟩ := (mem_tailPrismCells _ _ _ z).mp hz
  rw [← live_cover a (T i) (q i) (y i) (hOrdered i) (hX i)] at hp
  obtain ⟨p, hpL, hp⟩ := Finset.mem_biUnion.mp hp
  have hzp : z ∈ (tailPrismBox (start i) (height i) (primitive a (T i) (q i) (y i) p)).finsetCells := by
    rw [← tailPrismCells_box]
    exact (mem_tailPrismCells _ _ _ z).mpr ⟨hl, hu, hp⟩
  by_cases he : p = qIndex
  · subst p
    rw [show primitive a (T i) (q i) (y i) qIndex = square a (q i) from primitive_target _ _ _ _] at hzp
    exact core_subset_arena a T q y start height level length left right s
      (Finset.mem_biUnion.mpr ⟨.inl i, Finset.mem_univ _, native_q_subset_column a q start height level length left right s i hzp⟩)
  · exact Finset.mem_biUnion.mpr ⟨.inl ⟨i, ⟨p, Finset.mem_erase.mpr ⟨he, hpL⟩⟩⟩, Finset.mem_univ _, hzp⟩

theorem arena_eq {κ : Type} [Fintype κ] (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (left right s : ℤ)
    (hOrdered : ∀ i j, (T i).lower j ≤ (T i).upper j)
    (hX : ∀ i, (T i).upper 0 ≤ q i 0 ∨ q i 0 + (a : ℤ) ≤ (T i).lower 0) :
    arena a T q y start height level length left right s = coreArena a q start height level length left right s ∪
      Finset.univ.biUnion (localArena a T q y start height) := by
  ext z
  constructor
  · intro h
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp h
    cases p with
    | inl p => exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _,
        local_cell_subset a T q y start height level length left right s hOrdered hX p hp⟩)
    | inr p => exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hp⟩)
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · exact core_subset_arena a T q y start height level length left right s h
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
      exact local_subset_arena a T q y start height level length left right s hOrdered hX i hi







end ContinuousRectangleTilings.PrivateWrapper

end

/-! Boundary and nonspanning geometry retained by regular foreign enclosures. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem regularBoxEnclosure_nested_of_ordered {d C : ℕ} (hC : 0 < C)
    (B : HalfOpenLatticeBox d) (lo hi : Fin d → ℕ)
    (hB : ∀ j, (C : ℤ) ≤ B.upper j - B.lower j)
    (hlo : ∀ j, lo j ≤ regularBoxWidth B j / C)
    (hhi : ∀ j, hi j ≤ regularBoxWidth B j / C)
    (hOrder : ∀ j, (regularBoxEnclosure B C lo hi).lower j ≤ (regularBoxEnclosure B C lo hi).upper j) :
    (regularBoxEnclosure B C lo hi).IsNestedIn B := by
  intro j
  have hm := (regularIntervalCut_strictMonoOn (B.lower j) (regularBoxWidth B j) C hC).monotoneOn
  have hl := hm (Nat.zero_le _) (hlo j) (Nat.zero_le (lo j))
  have hu := hm (hhi j) (le_refl (regularBoxWidth B j / C)) (hhi j)
  rw [regularIntervalCut_start _ _ _ hC (regularBoxWidth_ge B C hB j)] at hl
  rw [regularIntervalCut_end, regularBoxWidth_cast B C hB j] at hu
  exact ⟨hl, hOrder j, by change regularIntervalCut _ _ _ _ ≤ B.upper j; omega⟩





end ContinuousRectangleTilings

end

/-! Sparse fat cuts from literal regular-grid enclosure endpoints. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings





theorem regularBoxEnclosure_hasRegularEndpoints {d : ℕ} (B : HalfOpenLatticeBox d) (C : ℕ)
    (lo hi : Fin d → ℕ) (hlo : ∀ j, lo j ≤ regularBoxWidth B j / C)
    (hhi : ∀ j, hi j ≤ regularBoxWidth B j / C) : HasRegularEndpoints B C (regularBoxEnclosure B C lo hi) :=
  fun j => ⟨lo j, hlo j, hi j, hhi j, rfl, rfl⟩









end ContinuousRectangleTilings

end

/-! A fat endpoint grid for actual source cuts, phased private columns and the opposite spine endpoint. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings

theorem regularIntervalCut_gap_of_lt (start : ℤ) (N C l r : ℕ) (hC : 0 < C)
    (hl : l ≤ N / C) (hr : r ≤ N / C)
    (hLt : regularIntervalCut start N C l < regularIntervalCut start N C r) :
    (C : ℤ) ≤ regularIntervalCut start N C r - regularIntervalCut start N C l := by
  have hMono := (regularIntervalCut_strictMonoOn start N C hC).monotoneOn
  have hlr : l < r := by
    by_contra! hle
    exact (not_lt_of_ge (hMono hr hl hle)) hLt
  have hWidth := (regularIntervalCut_width start N C l hC (hlr.trans_le hr)).1
  have hStep := hMono (by omega : l + 1 ≤ N / C) hr (by omega : l + 1 ≤ r)
  omega

namespace PrivateWrapper





end PrivateWrapper
end ContinuousRectangleTilings

end

/-! Interior phased endpoints are actual cuts of the clipped regular grid. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

theorem regularIntervalCut_modEq_of_lt (start : ℤ) (N C k : ℕ) (hk : k < N / C) :
    regularIntervalCut start N C k ≡ start [ZMOD (C : ℤ)] := by
  rw [regularIntervalCut, if_pos hk]
  have hp : ((k * C : ℕ) : ℤ) ≡ 0 [ZMOD (C : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr (dvd_mul_left C k))
  simpa only [add_zero] using (Int.ModEq.refl start).add hp

theorem regularIntervalCut_exists_of_phase (start x : ℤ) (N C : ℕ) (hC : 0 < C)
    (hPhase : x ≡ start [ZMOD (C : ℤ)]) (hLower : start ≤ x)
    (hUpper : x + (C : ℤ) ≤ start + N) :
    ∃ k ≤ N / C, x = regularIntervalCut start N C k := by
  have hPos : (0 : ℤ) < C := Int.natCast_pos.mpr hC
  have hd : (C : ℤ) ∣ x - start := Int.modEq_zero_iff_dvd.mp
    (by simpa only [sub_self] using hPhase.sub (Int.ModEq.refl start))
  obtain ⟨q, hq⟩ := hd
  have hqNonneg : 0 ≤ q := by
    by_contra! hn
    have hm := mul_neg_of_pos_of_neg hPos hn
    omega
  have hqCast : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hqNonneg
  have hMul : (q.toNat + 1) * C ≤ N := by
    apply Int.ofNat_le.mp
    push_cast
    rw [hqCast]
    nlinarith
  have hIndex : q.toNat < N / C := by
    have hh := (Nat.le_div_iff_mul_le hC).mpr hMul
    omega
  refine ⟨q.toNat, hIndex.le, ?_⟩
  rw [regularIntervalCut, if_pos hIndex]
  push_cast
  rw [hqCast, mul_comm]
  omega

theorem regularIntervalCut_window_endpoints (start x : ℤ) (N C : ℕ) (hC : 0 < C)
    (hPhase : x ≡ start [ZMOD (C : ℤ)]) (hLower : start ≤ x)
    (hUpper : x + 2 * (C : ℤ) ≤ start + N) :
    (∃ k ≤ N / C, x = regularIntervalCut start N C k) ∧
      ∃ k ≤ N / C, x + (C : ℤ) = regularIntervalCut start N C k := by
  have hPeriod : (C : ℤ) ≡ 0 [ZMOD (C : ℤ)] := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have hNextPhase : x + (C : ℤ) ≡ start [ZMOD (C : ℤ)] := by simpa only [add_zero] using hPhase.add hPeriod
  exact ⟨regularIntervalCut_exists_of_phase start x N C hC hPhase hLower (by omega),
    regularIntervalCut_exists_of_phase start (x + C) N C hC hNextPhase (by omega) (by omega)⟩

theorem HasRegularEndpoints.lower_modEq {d C : ℕ} {ambient source : HalfOpenLatticeBox d}
    (h : HasRegularEndpoints ambient C source) (hC : 0 < C)
    (hPositive : ∀ j, source.lower j < source.upper j) (j : Fin d) :
    source.lower j ≡ ambient.lower j [ZMOD (C : ℤ)] := by
  obtain ⟨l, hl, r, hr, hL, hU⟩ := h j
  have hLt : regularIntervalCut (ambient.lower j) (regularBoxWidth ambient j) C l <
      regularIntervalCut (ambient.lower j) (regularBoxWidth ambient j) C r := by rw [← hL, ← hU]; exact hPositive j
  have hlr : l < r := by
    by_contra! hn
    have hm := (regularIntervalCut_strictMonoOn (ambient.lower j) (regularBoxWidth ambient j) C hC).monotoneOn hr hl hn
    omega
  rw [hL]
  exact regularIntervalCut_modEq_of_lt _ _ _ _ (hlr.trans_le hr)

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

/-! Exact own-port intersections and residuals for marked native exits. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings









open TerminalEscapes SparseDetours



namespace RodTerminalEscapes

theorem MarkedEscapeSpec.localArena_protected {κ ι : Type}
    {I : Finset κ} {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ} {B : HalfOpenLatticeBox 2}
    {N K M width a gap margin : ℕ} {q : κ → Site 2} {y : κ → ℤ}
    (h : MarkedEscapeSpec I J T R normal own start height B N K M width a gap margin q y)
    (i : κ) (hi : i ∈ I) (r : ι) (hr : r ∈ J) (hOther : r ≠ own i) :
    Disjoint (PrivateWrapper.localArena a T q y start height i) (R r).finsetCells := by
  classical
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have hn := (mem_tailPrismCells _ _ _ u).mp hu
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hn.2.2
  have huK : u ∈ (tailPrismBox (start i) (height i) (piece a (T i) (q i) (y i) k)).finsetCells := by
    rw [← tailPrismCells_box]
    exact (mem_tailPrismCells _ _ _ u).mpr ⟨hn.1, hn.2.1, hk⟩
  exact Finset.disjoint_left.mp ((h.localProtected i hi r hr hOther k).disjoint_finsetCells (Int.natCast_nonneg gap)) huK hv



end RodTerminalEscapes
end ContinuousRectangleTilings

end

/-!
# Actual quantitative placement of the central marked wrapper

Columns are selected against the complete rod inventory. The common
movie interval is selected against native rooms and non-target rods;
only endpoints of long target-normal rods enter that search. The true
short-coordinate exclusions then certify every common stem and spine.
-/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes SparseDetours PrivateColumnPlacement RodTerminalEscapes








theorem SelectedPlacement.sourceX {κ ι : Type} [Fintype κ]
    {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (h : SelectedPlacement J T R normal own start height B lower upper phase N K M width a gap margin length q y level spineY) :
    ∀ i, (T i).upper 0 ≤ q i 0 ∨ q i 0 + (a : ℤ) ≤ (T i).lower 0 := by
  intro i
  have hc := h.native.terminalClear i (Finset.mem_univ _) i (Finset.mem_univ _) 0
  change q i 0 + (a : ℤ) + gap ≤ (T i).lower 0 ∨ (T i).upper 0 + (gap : ℤ) ≤ q i 0 at hc
  rcases hc with hc | hc
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)

theorem SelectedPlacement.core_protected {κ ι : Type} [Fintype κ]
    {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (h : SelectedPlacement J T R normal own start height B lower upper phase N K M width a gap margin length q y level spineY)
    (r : ι) (hr : r ∈ J) :
    Disjoint (coreArena a q start height level length (leftEdge B margin) (rightEdge B margin) spineY) (R r).finsetCells := by
  classical
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨v, _, hu⟩ := Finset.mem_biUnion.mp hu
  have hSep : (coreCell a q start height level length (leftEdge B margin) (rightEdge B margin) spineY v).SeparatedBy (R r) gap := by
    cases v with
    | inl i => exact h.native.columnRod i (Finset.mem_univ _) r hr _ _
    | inr v =>
      cases v with
      | inl i => exact h.stemsProtected i r hr
      | inr v => exact h.spineProtected r hr
  exact Finset.disjoint_left.mp (hSep.disjoint_finsetCells (Int.natCast_nonneg gap)) hu hv

end ContinuousRectangleTilings.PrivateWrapper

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

/-! Discover actual regular-grid labels for selected native columns and escape bands. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

variable {κ ι : Type} [Fintype κ]
  {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
  {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
  {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K mesh width gap margin length : ℕ}
  {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
  (S : SelectedPlacement J T R normal own start height B lower upper phase N K mesh width mesh gap margin length q y level spineY)

include S

theorem SelectedPlacement.source_lower_phase
    (hRegular : ∀ i, HasRegularEndpoints B mesh (T i)) (i : κ) (j : Fin 2) :
    (T i).lower j ≡ B.lower j [ZMOD (mesh : ℤ)] := by
  apply (hRegular i).lower_modEq S.periodPositive
  intro k
  have hh := S.sourceFat i k
  have hp : (0 : ℤ) < mesh := Int.natCast_pos.mpr S.periodPositive
  omega

theorem SelectedPlacement.q_regular_cut_labels
    (hRegular : ∀ i, HasRegularEndpoints B mesh (T i)) (hMargin : mesh ≤ margin)
    (i : κ) (j : Fin 2) :
    (∃ k ≤ regularBoxWidth B j / mesh, q i j = regularIntervalCut (B.lower j) (regularBoxWidth B j) mesh k) ∧
      ∃ k ≤ regularBoxWidth B j / mesh, q i j + (mesh : ℤ) = regularIntervalCut (B.lower j) (regularBoxWidth B j) mesh k := by
  have hBounds := S.native.columns i (Finset.mem_univ _) j
  have hm : (mesh : ℤ) ≤ margin := Int.ofNat_le.mpr hMargin
  have hB (k : Fin 2) : (mesh : ℤ) ≤ B.upper k - B.lower k := by
    have hh := S.columnRoom k
    have hn : (0 : ℤ) ≤ PrivateColumnPlacement.lookupWidth N (N + K) mesh width mesh gap := Int.natCast_nonneg _
    omega
  apply regularIntervalCut_window_endpoints (B.lower j) (q i j) (regularBoxWidth B j) mesh S.periodPositive
    (hBounds.2.2.2.trans (S.source_lower_phase hRegular i j))
  · omega
  · rw [regularBoxWidth_cast B mesh hB j]
    omega

theorem SelectedPlacement.y_regular_cut_labels
    (hRegular : ∀ i, HasRegularEndpoints B mesh (T i))
    (hUpper : ∀ i, y i + 2 * (mesh : ℤ) ≤ B.upper 1) (i : κ) :
    (∃ k ≤ regularBoxWidth B 1 / mesh, y i = regularIntervalCut (B.lower 1) (regularBoxWidth B 1) mesh k) ∧
      ∃ k ≤ regularBoxWidth B 1 / mesh, y i + (mesh : ℤ) = regularIntervalCut (B.lower 1) (regularBoxWidth B 1) mesh k := by
  have hLower : B.lower 1 ≤ y i := (S.native.escape.inside i (Finset.mem_univ _) 1 1).1
  have hB (k : Fin 2) : (mesh : ℤ) ≤ B.upper k - B.lower k := by
    have hh := S.columnRoom k
    have hn : (0 : ℤ) ≤ PrivateColumnPlacement.lookupWidth N (N + K) mesh width mesh gap := Int.natCast_nonneg _
    have hm : (0 : ℤ) ≤ margin := Int.natCast_nonneg _
    omega
  apply regularIntervalCut_window_endpoints (B.lower 1) (y i) (regularBoxWidth B 1) mesh S.periodPositive
    ((S.native.escape.phase i (Finset.mem_univ _)).trans (S.source_lower_phase hRegular i 1)) hLower
  rw [regularBoxWidth_cast B mesh hB 1]
  have hh := hUpper i
  omega



end ContinuousRectangleTilings.PrivateWrapper

end

/-! Every actual native primitive has endpoints in the common regular grid. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings



theorem regularCutAt_min {d C : ℕ} {ambient : HalfOpenLatticeBox d} {j : Fin d} {x y : ℤ}
    (hx : RegularCutAt ambient C j x) (hy : RegularCutAt ambient C j y) : RegularCutAt ambient C j (min x y) := by
  rcases le_total x y with hh | hh
  · simpa only [min_eq_left hh] using hx
  · simpa only [min_eq_right hh] using hy

theorem regularCutAt_max {d C : ℕ} {ambient : HalfOpenLatticeBox d} {j : Fin d} {x y : ℤ}
    (hx : RegularCutAt ambient C j x) (hy : RegularCutAt ambient C j y) : RegularCutAt ambient C j (max x y) := by
  rcases le_total x y with hh | hh
  · simpa only [max_eq_right hh] using hy
  · simpa only [max_eq_left hh] using hx

theorem HasRegularEndpoints.of_cutAt {d C : ℕ} {ambient box : HalfOpenLatticeBox d}
    (hLower : ∀ j, RegularCutAt ambient C j (box.lower j))
    (hUpper : ∀ j, RegularCutAt ambient C j (box.upper j)) : HasRegularEndpoints ambient C box := by
  intro j
  obtain ⟨l, hl, hL⟩ := hLower j
  obtain ⟨r, hr, hU⟩ := hUpper j
  exact ⟨l, hl, r, hr, hL, hU⟩

theorem TerminalEscapePartition.primitive_regularEndpoints
    {ambient T : HalfOpenLatticeBox 2} {C a : ℕ} {q : Site 2} {y : ℤ}
    (hT : HasRegularEndpoints ambient C T)
    (hQ : ∀ j, RegularCutAt ambient C j (q j) ∧ RegularCutAt ambient C j (q j + (a : ℤ)))
    (hY : RegularCutAt ambient C 1 y ∧ RegularCutAt ambient C 1 (y + (a : ℤ)))
    (index : TerminalEscapePartition.Index) :
    HasRegularEndpoints ambient C (TerminalEscapePartition.primitive a T q y index) := by
  have hTL (j) : RegularCutAt ambient C j (T.lower j) := by obtain ⟨l, hl, _, _, hL, _⟩ := hT j; exact ⟨l, hl, hL⟩
  have hTU (j) : RegularCutAt ambient C j (T.upper j) := by obtain ⟨_, _, r, hr, _, hU⟩ := hT j; exact ⟨r, hr, hU⟩
  have hQL (j) := (hQ j).1
  have hQU (j) := (hQ j).2
  obtain ⟨hYL, hYU⟩ := hY
  have hMaxQA : RegularCutAt ambient C 1 (max (q 1) y + (a : ℤ)) := by
    rw [← max_add_add_right]
    exact regularCutAt_max (hQU 1) hYU
  apply HasRegularEndpoints.of_cutAt
  all_goals
    intro j
    cases index with
    | inl k =>
      fin_cases k <;> fin_cases j <;>
        dsimp only [TerminalEscapePartition.primitive, TerminalEscapePartition.sourcePart,
          TerminalEscapePartition.verticalPart, TerminalEscapePartition.rectangle] <;>
        aesop (add safe apply [regularCutAt_min, regularCutAt_max])
    | inr rest =>
      cases rest with
      | inl k =>
        fin_cases k <;> fin_cases j <;>
          dsimp only [TerminalEscapePartition.primitive, TerminalEscapePartition.targetPart,
            TerminalEscapePartition.verticalPart, TerminalEscapePartition.rectangle] <;>
          aesop (add safe apply [regularCutAt_min, regularCutAt_max])
      | inr z =>
        fin_cases j <;>
          simp only [TerminalEscapePartition.primitive, Sum.elim_inr, TerminalEscapePartition.corridor]
        all_goals
          split_ifs <;> dsimp only [TerminalEscapePartition.rectangle] <;>
            aesop (add safe apply [regularCutAt_min, regularCutAt_max])

theorem PrivateWrapper.SelectedPlacement.native_primitives_regularEndpoints {κ ι : Type} [Fintype κ]
    {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K mesh width gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : PrivateWrapper.SelectedPlacement J T R normal own start height B lower upper phase N K mesh width mesh gap margin length q y level spineY)
    (hRegular : ∀ i, HasRegularEndpoints B mesh (T i)) (hMargin : mesh ≤ margin)
    (hUpper : ∀ i, y i + 2 * (mesh : ℤ) ≤ B.upper 1)
    (i : κ) (index : TerminalEscapePartition.Index) :
    HasRegularEndpoints B mesh (TerminalEscapePartition.primitive mesh (T i) (q i) (y i) index) := by
  exact TerminalEscapePartition.primitive_regularEndpoints (hRegular i)
    (fun j => S.q_regular_cut_labels hRegular hMargin i j)
    (S.y_regular_cut_labels hRegular hUpper i) index

end ContinuousRectangleTilings

end

/-! A cap annulus around one unchanged native escape has bounded complexity.
Its depth and emitting aperture do not depend on the number of native rooms. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes









theorem RegularCutAt.gap {d C : ℕ} {B : HalfOpenLatticeBox d} {j : Fin d} {x y : ℤ}
    (hC : 0 < C) (hx : RegularCutAt B C j x) (hy : RegularCutAt B C j y)
    (hxy : x < y) : (C : ℤ) ≤ y - x := by
  obtain ⟨l, hl, rfl⟩ := hx
  obtain ⟨r, hr, rfl⟩ := hy
  exact regularIntervalCut_gap_of_lt _ _ _ _ _ hC hl hr hxy









end ContinuousRectangleTilings

end

/-! The unchanged actual output of a cap/native producer is a legal old
inventory in a one-sided collar starting at the producer's literal face. -/

set_option autoImplicit false
set_option maxHeartbeats 5600000
noncomputable section

namespace ContinuousRectangleTilings







theorem ExteriorReceiver.sourceCollar_normal_geometry
    {P : Finset (Box 3)} {M a K gap : ℕ} {R : HalfOpenLatticeBox 3}
    (X : ExteriorReceiver P M a K gap R) (height : ℕ) :
    (R.upper 0 ≤ X.sourceCollarStart height ∨ X.sourceCollarStart height + (height : ℤ) ≤ R.lower 0) ∧
    (if X.reflected then X.sourceCollarStart height + (height : ℤ) = R.lower 0
      else X.sourceCollarStart height = R.upper 0) := by
  cases hr : X.reflected <;> simp [ExteriorReceiver.sourceCollarStart, hr]



end ContinuousRectangleTilings

end

/-! The actual private collector avoids its incoming filled producers.
At the own source, literal one-sided normal geometry replaces the global
foreign-gap hypothesis; every other piece uses the selected registry. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

theorem SelectedPlacement.arena_disjoint_registeredProducers {κ ι : Type} [Fintype κ]
    {mesh : ℕ} {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N rodCount width gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : SelectedPlacement J T R normal own start height B lower upper phase
      N rodCount mesh width mesh gap margin length q y level spineY)
    (hOwnSide : ∀ i, (R (own i)).upper 0 ≤ start i ∨ start i + (height i : ℤ) ≤ (R (own i)).lower 0) :
    Disjoint (arena mesh T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY)
      (J.biUnion fun r => (R r).finsetCells) := by
  classical
  have hT (i : κ) (j : Fin 2) : (T i).lower j ≤ (T i).upper j := (S.sourceInside i j).2.1
  rw [arena_eq mesh T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY hT S.sourceX]
  apply Finset.disjoint_left.mpr
  intro u hu hr
  obtain ⟨r, hr, hR⟩ := Finset.mem_biUnion.mp hr
  rcases Finset.mem_union.mp hu with hCore | hNative
  · exact Finset.disjoint_left.mp (S.core_protected r hr) hCore hR
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hNative
    by_cases he : r = own i
    · subst r
      obtain ⟨hl, hh, _⟩ := (mem_tailPrismCells _ _ _ u).mp hi
      have hR0 := ((R (own i)).mem_finsetCells_iff u).mp hR 0
      rcases hOwnSide i with hs | hs <;> omega
    · exact Finset.disjoint_left.mp (S.native.localArena_protected i (Finset.mem_univ _) r hr he) hi hR



theorem SelectedPlacement.arena_normal_range {κ ι : Type} [Fintype κ]
    {mesh : ℕ} {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N rodCount width gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : SelectedPlacement J T R normal own start height B lower upper phase
      N rodCount mesh width mesh gap margin length q y level spineY)
    (hSource : ∀ i, lower ≤ start i ∧ start i + (height i : ℤ) ≤ upper) :
    ∀ u ∈ arena mesh T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY,
      lower ≤ u 0 ∧ u 0 < upper := by
  classical
  have hl : lower ≤ level := by have h := S.commonLower; omega
  have hh : level + (length : ℤ) ≤ upper := by have h := S.commonUpper; omega
  intro u hu
  rw [arena_eq mesh T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY
    (fun i j => (S.sourceInside i j).2.1) S.sourceX] at hu
  rcases Finset.mem_union.mp hu with hCore | hNative
  · obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hCore
    cases v with
    | inl i =>
      change u ∈ (tailPrismBox (columnStart start level i) (columnHeight start height level length i) (SparseDetours.square mesh (q i))).finsetCells at hv
      rw [← tailPrismCells_box] at hv
      obtain ⟨hlo, hhi, _⟩ := (mem_tailPrismCells _ _ _ u).mp hv
      rw [columnHeight_cast] at hhi
      change min (start i) level ≤ u 0 at hlo
      have hs := hSource i
      dsimp only [columnStart, columnFinish] at hhi
      omega
    | inr v =>
      cases v with
      | inl i =>
        change u ∈ (tailPrismBox level length (PrivateColumnComb.stem mesh (q i) spineY)).finsetCells at hv
        rw [← tailPrismCells_box] at hv
        have hn := (mem_tailPrismCells _ _ _ u).mp hv
        exact ⟨hl.trans hn.1, hn.2.1.trans_le hh⟩
      | inr v =>
        change u ∈ (tailPrismBox level length (PrivateColumnComb.spine mesh (leftEdge B margin) (rightEdge B margin) spineY)).finsetCells at hv
        rw [← tailPrismCells_box] at hv
        have hn := (mem_tailPrismCells _ _ _ u).mp hv
        exact ⟨hl.trans hn.1, hn.2.1.trans_le hh⟩
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hNative
    obtain ⟨hlo, hhi, _⟩ := (mem_tailPrismCells _ _ _ u).mp hi
    exact ⟨(hSource i).1.trans hlo, hhi.trans_le (hSource i).2⟩



end ContinuousRectangleTilings.PrivateWrapper

end

/-! A genuine small outlet window is enclosed by regular cells even at an
ambient wall. No late margin is imposed on the old window itself. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_boundaryProducerWindow (mesh : ℕ+) (B W : HalfOpenLatticeBox 2)
    (hB : ∀ j, (mesh : ℤ) ≤ B.upper j - B.lower j)
    (hW : W.IsNestedIn B) (hWPos : ∀ j, W.lower j < W.upper j) :
    ∃ T : HalfOpenLatticeBox 2, T.IsNestedIn B ∧ HasRegularEndpoints B mesh T ∧
      W.IsNestedIn T ∧
      ∀ j, (mesh : ℤ) ≤ T.upper j - T.lower j ∧
        T.upper j - T.lower j ≤ W.upper j - W.lower j + 4 * (mesh : ℤ) ∧
        W.lower j - T.lower j ≤ 2 * (mesh : ℤ) ∧
        T.upper j - W.upper j ≤ 2 * (mesh : ℤ) := by
  classical
  let n := fun j => regularBoxWidth B j
  let cut := fun j => regularIntervalCut (B.lower j) (n j) mesh
  have hEnd (j : Fin 2) : B.lower j + (n j : ℤ) = B.upper j := by
    dsimp [n]
    rw [regularBoxWidth_cast B mesh hB j]
    omega
  have hN (j : Fin 2) : (mesh : ℕ) ≤ n j := regularBoxWidth_ge B mesh hB j
  have hLo (j : Fin 2) : ∃ k : Fin (n j / mesh), cut j k.val ≤ W.lower j ∧ W.lower j < cut j (k.val + 1) := by
    apply (existsUnique_regularIntervalCell (B.lower j) (n j) mesh mesh.pos (hN j) (W.lower j) ?_).exists
    rw [hEnd]
    exact ⟨(hW j).1, (hWPos j).trans_le (hW j).2.2⟩
  have hHi (j : Fin 2) : ∃ k : Fin (n j / mesh), cut j k.val ≤ W.upper j - 1 ∧ W.upper j - 1 < cut j (k.val + 1) := by
    apply (existsUnique_regularIntervalCell (B.lower j) (n j) mesh mesh.pos (hN j) (W.upper j - 1) ?_).exists
    rw [hEnd]
    have hn := hW j
    have hp := hWPos j
    constructor <;> omega
  choose lo hlo using hLo
  choose hi hhi using hHi
  let T := regularBoxEnclosure B mesh (fun j => (lo j).val) (fun j => (hi j).val + 1)
  have hLoBound (j : Fin 2) : (lo j).val ≤ regularBoxWidth B j / mesh := (lo j).isLt.le
  have hHiBound (j : Fin 2) : (hi j).val + 1 ≤ regularBoxWidth B j / mesh := (hi j).isLt
  have hNest (j : Fin 2) : T.lower j ≤ W.lower j ∧ W.lower j ≤ W.upper j ∧ W.upper j ≤ T.upper j := by
    have hl := hlo j
    have hh := hhi j
    change cut j (lo j).val ≤ W.lower j ∧ W.lower j ≤ W.upper j ∧ W.upper j ≤ cut j ((hi j).val + 1)
    exact ⟨hl.1, (hWPos j).le, by omega⟩
  have hRegular : HasRegularEndpoints B mesh T :=
    regularBoxEnclosure_hasRegularEndpoints B mesh _ _ hLoBound hHiBound
  refine ⟨T, regularBoxEnclosure_nested_of_ordered mesh.pos B _ _ hB hLoBound hHiBound
    (fun j => (hNest j).1.trans ((hNest j).2.1.trans (hNest j).2.2)), hRegular,
    (fun j => ⟨(hNest j).1, (hWPos j).le, (hNest j).2.2⟩), ?_⟩
  intro j
  have hn := hNest j
  have hp : T.lower j < T.upper j := hn.1.trans_lt ((hWPos j).trans_le hn.2.2)
  have hl := hlo j
  have hh := hhi j
  have hLoWidth := (regularIntervalCut_width (B.lower j) (n j) mesh (lo j).val mesh.pos (lo j).isLt).2
  have hHiWidth := (regularIntervalCut_width (B.lower j) (n j) mesh (hi j).val mesh.pos (hi j).isLt).2
  change cut j ((lo j).val + 1) - cut j (lo j).val ≤ 2 * (mesh : ℤ) at hLoWidth
  change cut j ((hi j).val + 1) - cut j (hi j).val ≤ 2 * (mesh : ℤ) at hHiWidth
  have hEL : T.lower j = cut j (lo j).val := rfl
  have hEU : T.upper j = cut j ((hi j).val + 1) := rfl
  have hL : W.lower j - T.lower j ≤ 2 * (mesh : ℤ) := by rw [hEL]; omega
  have hU : T.upper j - W.upper j ≤ 2 * (mesh : ℤ) := by rw [hEU]; omega
  obtain ⟨l, hll, r, hrr, hLower, hUpper⟩ := hRegular j
  have hFat : (mesh : ℤ) ≤ T.upper j - T.lower j :=
    RegularCutAt.gap mesh.pos ⟨l, hll, hLower⟩ ⟨r, hrr, hUpper⟩ hp
  exact ⟨hFat, by omega, hL, hU⟩

theorem producerBoundarySource_expansion {P : Finset (Box 3)} {M a K gap : ℕ} {R : HalfOpenLatticeBox 3}
    (X : ExteriorReceiver P M a K gap R) (W T : HalfOpenLatticeBox 2) (mesh height : ℕ)
    (hExpansion : ∀ j, W.lower j - T.lower j ≤ 2 * (mesh : ℤ) ∧ T.upper j - W.upper j ≤ 2 * (mesh : ℤ)) :
    ∀ j, (tailPrismBox (X.sourceCollarStart height) height T).upper j ≤
        (producerWindowSeed X W).upper j + ((height + 2 * mesh : ℕ) : ℤ) ∧
      (producerWindowSeed X W).lower j - ((height + 2 * mesh : ℕ) : ℤ) ≤
        (tailPrismBox (X.sourceCollarStart height) height T).lower j := by
  have hAM : (0 : ℤ) ≤ (a : ℤ) * M := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp only [producerWindowSeed, tailPrismBox, Fin.cons_zero]
    unfold ExteriorReceiver.sourceCollarStart
    by_cases hr : X.reflected = true
    · simp only [if_pos hr]
      push_cast
      omega
    · simp only [if_neg hr]
      push_cast
      omega
  · have hh := hExpansion k
    simp only [producerWindowSeed, tailPrismBox, Fin.cons_succ]
    push_cast
    omega

theorem PrivateWrapper.SelectedPlacement.live_fat_of_regular_windows {κ ι : Type} [Fintype κ]
    {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : PrivateWrapper.SelectedPlacement J T R normal own start height B lower upper phase
      N K M width a gap margin length q y level spineY)
    (hM : 0 < M) (ha : a = M) (hMargin : M ≤ margin)
    (hRegular : ∀ i, HasRegularEndpoints B M (T i)) (hUpper : ∀ i, y i + 2 * (M : ℤ) ≤ B.upper 1) :
    ∀ i v, v ∈ TerminalEscapePartition.live a (T i) (q i) (y i) → ∀ j,
      (M : ℤ) ≤ (TerminalEscapePartition.primitive a (T i) (q i) (y i) v).upper j -
        (TerminalEscapePartition.primitive a (T i) (q i) (y i) v).lower j := by
  subst a
  intro i v hv j
  have hReg := S.native_primitives_regularEndpoints hRegular hMargin hUpper i v j
  obtain ⟨l, hl, r, hr, hLower, hUpper⟩ := hReg
  exact RegularCutAt.gap hM ⟨l, hl, hLower⟩ ⟨r, hr, hUpper⟩
    ((TerminalEscapePartition.mem_live _ _ _ _ _).mp hv j)

end ContinuousRectangleTilings

end

/-! Simultaneous private collector placement retains outlet windows near
ambient walls. Its regular source boxes are constructed by clipping cells;
no late margin hypothesis is imposed on the original small windows. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes TerminalEscapePartition PrivateColumnPlacement RodTerminalEscapes

theorem exists_selectedHeterogeneousBoundaryProducerWindows_p2mProof_8cbf02e0a3f7
    {P : Finset (Box 3)} {M a : ℕ}
    {κ ι : Type} [Fintype κ] {producerK producerGap : κ → ℕ}
    (J : Finset ι) (R : ι → HalfOpenLatticeBox 3) (normal : ι → Fin 3) (own : κ → ι)
    (X : ∀ i, ExteriorReceiver P M a (producerK i) (producerGap i) (R (own i)))
    (window : κ → HalfOpenLatticeBox 2)
    (mesh : ℕ+) (frameBound rodBound height N K gap margin length : ℕ)
    (B : HalfOpenLatticeBox 2) (lower upper phase : ℤ)
    (_hAxis : ∀ i, (X i).axis = 0)
    (hWindowPositive : ∀ (i : κ) (j : Fin 2), (window i).lower j < (window i).upper j)
    (hFrameBound : ∀ (i : κ) (j : Fin 2),
      (window i).upper j - (window i).lower j ≤ (frameBound : ℤ))
    (hN : Fintype.card κ ≤ N) (hK : J.card ≤ K)
    (hLength : (mesh : ℕ) ∣ length) (hMargin : (mesh : ℕ) ≤ margin)
    (hSourceNormal : ∀ i, lower ≤ (X i).sourceCollarStart height ∧
      (X i).sourceCollarStart height + (height : ℤ) ≤ upper)
    (hWindowInside : ∀ i, (window i).IsNestedIn B)
    (hRodWidth : ∀ r ∈ J, ∀ j, j ≠ normal r → (R r).upper j - (R r).lower j ≤ (rodBound : ℤ))
    (hColumnRoom : ∀ j, 2 * (lookupWidth N (N + K) mesh
      (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap : ℤ) + mesh + 2 * margin ≤ B.upper j - B.lower j)
    (hEscapeRoom : 2 * reach N mesh mesh mesh gap + mesh ≤ B.upper 1 - B.lower 1)
    (hSpineRoom : 2 * PrivateSpinePlacement.searchRadius N K mesh
      (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap + mesh + 2 * margin ≤ B.upper 1 - B.lower 1)
    (hFrameCarrier : ∀ i r, r ∈ J → r ≠ own i →
      (producerWindowSeed (X i) (window i)).SeparatedBy (R r)
        (RodTerminalEscapes.radius N K mesh (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap margin +
          gap + ((height + 2 * (mesh : ℕ) : ℕ) : ℤ)))
    (hFramePair : Pairwise fun i k => (producerWindowSeed (X i) (window i)).SeparatedBy (producerWindowSeed (X k) (window k))
      (2 * RodTerminalEscapes.radius N K mesh (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap margin +
        gap + 2 * ((height + 2 * (mesh : ℕ) : ℕ) : ℤ)))
    (hMovieRoom : (PrivateCommonInterval.budget N K mesh length (height + rodBound) gap : ℤ) + mesh + 2 * margin ≤ upper - lower) :
    ∃ T : κ → HalfOpenLatticeBox 2,
      (∀ i, HasRegularEndpoints B mesh (T i)) ∧
      (∀ i, (window i).IsNestedIn (T i)) ∧
      let start := fun i => (X i).sourceCollarStart height
    ∃ q y level spineY,
      PrivateWrapper.SelectedPlacement J T R normal own start (fun _ => height) B lower upper phase
        N K mesh (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap margin length q y level spineY ∧
      (∀ i v, v ∈ live mesh (T i) (q i) (y i) → ∀ j,
        (mesh : ℤ) ≤ (primitive mesh (T i) (q i) (y i) v).upper j -
          (primitive mesh (T i) (q i) (y i) v).lower j) ∧
      (∀ i j, (T i).lower j ≤ (window i).lower j ∧
        (window i).upper j ≤ (T i).upper j) ∧
      (∀ u ∈ PrivateWrapper.arena mesh T q y start (fun _ => height) level length
        (PrivateWrapper.leftEdge B margin) (PrivateWrapper.rightEdge B margin) spineY,
        lower ≤ u 0 ∧ u 0 < upper) ∧
      Disjoint (PrivateWrapper.arena mesh T q y start (fun _ => height) level length
        (PrivateWrapper.leftEdge B margin) (PrivateWrapper.rightEdge B margin) spineY)
        (J.biUnion fun r => (R r).finsetCells) ∧
      (∀ i, y i + 2 * (mesh : ℤ) ≤ B.upper 1) := by
  classical
  let start := fun i => (X i).sourceCollarStart height
  let width := frameBound + 4 * (mesh : ℕ) + rodBound
  let expansion := ((height + 2 * (mesh : ℕ) : ℕ) : ℤ)
  let radius := RodTerminalEscapes.radius N K mesh width mesh gap margin
  have hB (j : Fin 2) : (mesh : ℤ) ≤ B.upper j - B.lower j := by
    have hh := hColumnRoom j
    have hLookup : (0 : ℤ) ≤ (lookupWidth N (N + K) mesh width mesh gap : ℤ) := Int.natCast_nonneg _
    omega
  have hWindow (i : κ) := exists_boundaryProducerWindow mesh B (window i) hB
    (hWindowInside i) (hWindowPositive i)
  choose T hT hRegular hCovered hBounds using hWindow
  have hExpansion (i : κ) := producerBoundarySource_expansion (X i) (window i) (T i) mesh height
    (fun j => ⟨(hBounds i j).2.2.1, (hBounds i j).2.2.2⟩)
  have hCarrier (i : κ) (r : ι) (hr : r ∈ J) (hne : r ≠ own i) :
      (tailPrismBox (start i) height (T i)).SeparatedBy (R r) (radius + gap) := by
    obtain ⟨j, hj⟩ := hFrameCarrier i r hr hne
    have he := hExpansion i j
    change (tailPrismBox (start i) height (T i)).upper j ≤ (producerWindowSeed (X i) (window i)).upper j + expansion ∧
      (producerWindowSeed (X i) (window i)).lower j - expansion ≤ (tailPrismBox (start i) height (T i)).lower j at he
    rcases hj with hh | hh
    · exact ⟨j, Or.inl (by dsimp only [expansion, radius, width] at *; omega)⟩
    · exact ⟨j, Or.inr (by dsimp only [expansion, radius, width] at *; omega)⟩
  have hPair : Pairwise fun i k => (tailPrismBox (start i) height (T i)).SeparatedBy
      (tailPrismBox (start k) height (T k)) (2 * radius + gap) := by
    intro i k hik
    obtain ⟨j, hj⟩ := hFramePair hik
    have he := hExpansion i j
    have hf := hExpansion k j
    change (tailPrismBox (start i) height (T i)).upper j ≤ (producerWindowSeed (X i) (window i)).upper j + expansion ∧
      (producerWindowSeed (X i) (window i)).lower j - expansion ≤ (tailPrismBox (start i) height (T i)).lower j at he
    change (tailPrismBox (start k) height (T k)).upper j ≤ (producerWindowSeed (X k) (window k)).upper j + expansion ∧
      (producerWindowSeed (X k) (window k)).lower j - expansion ≤ (tailPrismBox (start k) height (T k)).lower j at hf
    rcases hj with hh | hh
    · exact ⟨j, Or.inl (by dsimp only [expansion, radius, width] at *; omega)⟩
    · exact ⟨j, Or.inr (by dsimp only [expansion, radius, width] at *; omega)⟩
  obtain ⟨q, y, level, spineY, S, hYUpper⟩ := PrivateWrapper.exists_selectedPlacement_gridMargin J T R normal own start
    (fun _ => height) B lower upper phase N K mesh width mesh gap margin length (height + rodBound)
    hN hK hLength hT
    (fun i j => (hBounds i j).1)
    (fun i j => ((hBounds i j).2.1.trans (by have hw := hFrameBound i j; dsimp [width]; omega)))
    (fun r hr j hj => (hRodWidth r hr j hj).trans (by dsimp [width]; omega))
    hColumnRoom hEscapeRoom hSpineRoom hCarrier hPair (fun _ => Nat.le_add_right _ _)
    (fun r hr hn => (hRodWidth r hr 0 (Ne.symm hn)).trans (by push_cast; omega)) hMovieRoom
  refine ⟨T, hRegular, hCovered, q, y, level, spineY, S, ?_, ?_, S.arena_normal_range hSourceNormal, ?_, ?_⟩
  · exact S.live_fat_of_regular_windows mesh.pos rfl hMargin hRegular
      (fun i => by simpa only [two_mul, add_assoc] using hYUpper i)
  · intro i j
    exact ⟨(hCovered i j).1, (hCovered i j).2.2⟩
  · exact S.arena_disjoint_registeredProducers (fun i => ((X i).sourceCollar_normal_geometry height).1)
  · intro i
    simpa only [two_mul, add_assoc] using hYUpper i


end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_selectedHeterogeneousBoundaryProducerWindows_p2mProof_8cbf02e0a3f7 := @ContinuousRectangleTilings.exists_selectedHeterogeneousBoundaryProducerWindows_p2mProof_8cbf02e0a3f7
