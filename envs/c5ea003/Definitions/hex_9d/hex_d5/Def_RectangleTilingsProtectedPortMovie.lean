-- Prove2me | Definitions.hex_9d.hex_d5.Def_RectangleTilingsProtectedPortMovie
-- name    : RectangleTilingsProtectedPortMovie
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:43:00.455514+00:00
-- url     : https://prove2.me/theorems/9dd5c7f9-f3a0-55e7-ada7-18e9067f5e53
-- title:
--   RectangleTilingsProtectedPortMovie

import Mathlib.Data.List.GetD
import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Definitions.hex_f5.hex_9d.Def_RectangleTilingsProtectedStageComposition
import Definitions.hex_0c.hex_08.Def_RectangleTilingsTerminalBoundaryStage
import Definitions.hex_87.hex_63.Def_RectangleTilingsSidePortSchedule
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_dd.hex_6c.Def_RectangleTilingsParticleRestGaps
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_1c.hex_80.Def_RectangleTilingsSidePortPlacement
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_27.hex_35.Def_RectangleTilingsPlacedParticleCharge
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_1f.hex_72.Def_RectangleTilingsBottomEmission
import Definitions.hex_02.hex_4c.Def_RectangleTilingsTerminalCapThree

/-!
# Protected port movies

Positive absorption and dispersal stages are composed at their literal
heights. Stationary periodic gaps and the final terminal join leave
exactly the original port regions as holes.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ParticleBoundaryStages ParticleRestGaps SparseDetours TypedParticle

/-- The literal bottom-emission filling supplies the first stage certificate. -/
theorem bottomEmission_positiveBoundaryStage {P : Finset (Box 3)} {a H : ℕ}
    (base : Finset (Site 2)) (S : Boundary a) (holes : Finset (Site 3)) (start : ℤ)
    (hFits : S.Fits base H) (hHoles : holes ⊆ tailPrismCells start H base)
    (hDisj : Disjoint holes (S.tail start H))
    (hTile : FiniteRegionTiling P (stageRegion base (Boundary.empty a) S holes start H)) :
    PositiveBoundaryStage P base (Boundary.empty a) S holes start H := by
  refine ⟨by simp [Boundary.Fits, Boundary.empty], hFits, hHoles, ?_, ?_, hTile⟩
  · simp [Boundary.empty_prefix]
  · simpa only [Boundary.empty_prefix, Finset.empty_union] using hDisj



theorem ParticleRestGaps.RestLayout.shiftHeight {a C : ℕ} {base : HalfOpenLatticeBox 2}
    {S : Boundary a} (h : RestLayout C base S) (H : ℕ) : RestLayout C base (S.shiftHeight H) :=
  ⟨h.baseThick, h.nested, h.lowerGap, h.upperGap, h.separated⟩

/-- Extend the whole positive-stage certificate through a stationary
gap once the checked transverse background is available. -/
theorem ParticleBoundaryStages.PositiveBoundaryStage.extendRestingGap
    {P : Finset (Box 3)} {a H G : ℕ} {base : Finset (Site 2)} {input S : Boundary a}
    {extra : Finset (Site 3)} {start : ℤ}
    (h : PositiveBoundaryStage P base input S extra start H)
    (hGap : FiniteRegionTiling P (tailPrismCells (start + (H : ℤ)) G (base \ footprints S))) :
    PositiveBoundaryStage P base input S extra start (H + G) := by
  refine ⟨fits_of_le h.inputFits (Nat.le_add_right H G), fits_of_le h.outputFits (Nat.le_add_right H G),
    h.extraSubset.trans (tailPrismCells_height_mono start base (Nat.le_add_right H G)),
    input_disjoint_extended_tail base input S start H G h.inputFits h.outputFits h.reservesDisjoint,
    ?_, extend_stage_through_gap_positive base input S extra start H G
      h.inputFits h.outputFits h.extraSubset h.tile hGap⟩
  rw [tail_extend_gap S start H G (fun x hx => (h.outputFits x hx).1),
    ← Finset.union_assoc]
  refine Finset.disjoint_union_right.mpr ⟨h.extrasDisjoint, ?_⟩
  refine ((tailPrismCells_append base start H G).1.mono_left h.extraSubset).mono_right ?_
  intro u hu
  obtain ⟨hl, hh, hu⟩ := (mem_tailPrismCells _ _ _ u).mp hu
  exact (mem_tailPrismCells _ _ _ u).mpr ⟨hl, hh, footprints_subset h.outputFits hu⟩

private theorem periodic_prism_charge_zero {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ))
    (B : HalfOpenLatticeBox 2) (hB : ∀ i, B.lower i ≤ B.upper i)
    (start : ℤ) (H : ℕ) (hH : (M : ℕ) ∣ H) :
    finiteRegionCharge P (tailPrismCells start H B.finsetCells) = 0 := by
  have h := hP.terminalCap_charge_eq_whole_three M hM B hB start H 0 hH
  have h0 : finiteRegionCharge P ∅ = 0 := by simp [finiteRegionCharge]
  simpa only [tailPrismCells_zero, h0, Nat.add_zero] using h.symm

private theorem boundary_prism_charge_zero {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ))
    {a : ℕ} (S : Boundary a) (start : ℤ) (H : ℕ) (hH : (M : ℕ) ∣ H) :
    finiteRegionCharge P (tailPrismCells start H S.footprints) = 0 := by
  have he : tailPrismCells start H S.footprints =
      S.anchors.biUnion (fun p => tailPrismCells start H (square a p).finsetCells) := by
    ext u
    simp only [Boundary.footprints, mem_tailPrismCells, Finset.mem_biUnion]
    aesop
  have hDisj : (S.anchors : Set (Site 2)).PairwiseDisjoint
      (fun p => tailPrismCells start H (square a p).finsetCells) := by
    intro p hp q hq hpq
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp (S.disjoint hp hq hpq)
      ((mem_tailPrismCells _ _ _ u).mp hu).2.2 ((mem_tailPrismCells _ _ _ u).mp hv).2.2
  rw [he]
  have hsum : finiteRegionCharge P (S.anchors.biUnion (fun p => tailPrismCells start H (square a p).finsetCells)) =
      ∑ p ∈ S.anchors, finiteRegionCharge P (tailPrismCells start H (square a p).finsetCells) := by
    unfold finiteRegionCharge
    exact Finset.sum_biUnion hDisj
  rw [hsum]
  apply Finset.sum_eq_zero
  intro p _
  exact periodic_prism_charge_zero hP M hM (square a p)
    (fun i => le_add_of_nonneg_right (Int.natCast_nonneg a)) start H hH

/-- In a period-aligned positive stage with empty input, the surviving
canonical inventory records exactly the accumulated literal holes. -/
theorem protectedOpenStage_inventory_charge {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ))
    {a H : ℕ} (base : HalfOpenLatticeBox 2) (hBase : ∀ i, base.lower i ≤ base.upper i)
    (ha : Nat.ModEq (M : ℕ) a 1) (S : Boundary a) (holes : Finset (Site 3)) (start : ℤ)
    (hStart : start ≡ 0 [ZMOD (M : ℕ)]) (hH : (M : ℕ) ∣ H)
    (hStage : PositiveBoundaryStage P base.finsetCells (Boundary.empty a) S holes start H) :
    Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (S.inventory M)) =
      finiteRegionCharge P holes := by
  let full := tailPrismCells start H base.finsetCells
  let tail := S.tail start H
  have hSub : holes ∪ tail ⊆ full :=
    Finset.union_subset hStage.extraSubset (S.tail_subset hStage.outputFits start)
  have hTile : finiteRegionCharge P (full \ (holes ∪ tail)) = 0 := by
    simpa only [stageRegion, Boundary.empty_prefix, Finset.empty_union] using hStage.tile.charge_eq_zero
  have hReserve := finiteRegionCharge_sdiff_of_subset P full (holes ∪ tail) hSub
  rw [hTile, periodic_prism_charge_zero hP M hM base hBase start H hH, zero_sub] at hReserve
  have hDisj : Disjoint holes tail := by
    simpa only [Boundary.empty_prefix, Finset.empty_union] using hStage.extrasDisjoint
  have hEq := neg_eq_zero.mp hReserve.symm
  rw [finiteRegionCharge_union _ _ _ hDisj] at hEq
  have hWhole := boundary_prism_charge_zero hP M hM S start H hH
  rw [← S.reserves_of_stationary start H (fun p hp => (hStage.outputFits p hp).1),
    finiteRegionCharge_union _ _ _ (S.prefix_tail_disjoint start H)] at hWhole
  have hInv : Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (S.inventory M)) =
      finiteRegionCharge P (S.prefix start) :=
    bottomPortBoundary_inventory_charge hP M hM S.anchors (square a) S.height start ha hStart S rfl
  rw [hInv]
  exact add_right_cancel (hWhole.trans hEq.symm)

theorem ParticleBoundaryStages.Boundary.shiftHeight_add {a : ℕ} (S : Boundary a) (H K : ℕ) :
    (S.shiftHeight K).shiftHeight H = S.shiftHeight (H + K) := by
  cases S
  simp [Boundary.shiftHeight, Nat.add_assoc]

/-- A period-divisible change of the vertical origin preserves the
canonical inventory, including multiplicities of all occupied anchors. -/
theorem ParticleBoundaryStages.PhaseMatched.inventory_eq {a : ℕ} (M : ℕ+) {S T : Boundary a}
    (h : PhaseMatched M S T) : S.inventory M = T.inventory M := by
  simp only [Boundary.inventory, placedInventory_eq_sum]
  apply Finset.sum_congr h.1
  intro p hp
  have he : (PlacedParticle.mk p (S.height p)).kind M = (PlacedParticle.mk p (T.height p)).kind M := by
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    exact phase_congr M (Int.natCast_modEq_iff.mpr (h.2 p (h.1.symm ▸ hp)))
  rw [he]

theorem ParticleBoundaryStages.Boundary.inventory_shiftHeight_periodic {a H : ℕ}
    (S : Boundary a) (M : ℕ+) (hH : (M : ℕ) ∣ H) :
    (S.shiftHeight H).inventory M = S.inventory M := by
  have h : PhaseMatched M S S := ⟨rfl, fun _ _ => Nat.ModEq.refl _⟩
  exact (h.shiftHeight_left hH).inventory_eq M

/-- A port block consists of actual absorption and actual hole-free
dispersal certificates. Its parked output uses the same macro side. -/
structure ProtectedPortBlock (P : Finset (Box 3)) (M : ℕ+) (base : HalfOpenLatticeBox 2) (a : ℕ) where
  start : ℤ
  absorptionHeight : ℕ
  dispersalHeight : ℕ
  input : Boundary a
  emitted : Boundary a
  dispersalInput : Boundary a
  parked : Boundary a
  holes : Finset (Site 3)
  startPhase : start ≡ 0 [ZMOD (M : ℕ)]
  absorptionPeriod : (M : ℕ) ∣ absorptionHeight
  dispersalPeriod : (M : ℕ) ∣ dispersalHeight
  absorption : PositiveBoundaryStage P base.finsetCells input emitted holes start absorptionHeight
  dispersal : PositiveBoundaryStage P base.finsetCells dispersalInput parked ∅
    (start + (absorptionHeight : ℤ)) dispersalHeight
  matched : PhaseMatched M emitted dispersalInput

namespace ProtectedPortBlock

variable {P : Finset (Box 3)} {M : ℕ+} {base : HalfOpenLatticeBox 2} {a : ℕ}

def dispersalStart (b : ProtectedPortBlock P M base a) : ℤ := b.start + (b.absorptionHeight : ℤ)

def height (b : ProtectedPortBlock P M base a) : ℕ := b.absorptionHeight + b.dispersalHeight

def finish (b : ProtectedPortBlock P M base a) : ℤ := b.start + (b.height : ℤ)

theorem height_period (b : ProtectedPortBlock P M base a) : (M : ℕ) ∣ b.height :=
  dvd_add b.absorptionPeriod b.dispersalPeriod

theorem finish_phase (b : ProtectedPortBlock P M base a) : b.finish ≡ 0 [ZMOD (M : ℕ)] := by
  have h : ((M : ℕ) : ℤ) ∣ (b.height : ℤ) := by exact_mod_cast b.height_period
  simpa only [finish, add_zero] using b.startPhase.add (Int.modEq_zero_iff_dvd.mpr h)

/-- A supplied dispersal whose duration fits the reserved suffix stays
in its original work band, with the absorption's exact starting cut. -/
theorem finish_le_workInterval (b : ProtectedPortBlock P M base a) (padding : ℕ)
    (work : ℕ → ℕ) (hull : EventInterval)
    (hs : b.start = (sidePortAbsorptionInterval M padding hull).lower)
    (hh : b.absorptionHeight = (sidePortAbsorptionInterval M padding hull).width)
    (hd : b.dispersalHeight ≤ work hull.width) :
    b.finish ≤ (sidePortWorkInterval M padding work hull).upper := by
  obtain ⟨_, hEnd⟩ := sidePortAbsorptionInterval_reserved_work M padding work hull
  have hD : (b.dispersalHeight : ℤ) ≤ (work hull.width : ℤ) := Int.ofNat_le.mpr hd
  simp only [finish, height, Nat.cast_add, hs, hh, EventInterval.width_cast]
  omega

end ProtectedPortBlock

/-- Compose the bottom and the chronological side blocks, with a
positive rest fill in each actual gap. The final parked boundary retains
its local normalized types, shifted to the literal global cut. -/
theorem exists_protectedPortMovie_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ))
      (base : HalfOpenLatticeBox 2) (a : ℕ) (blocks : ℕ → ProtectedPortBlock P M base a),
      C ≤ a → (∀ i, base.lower i ≤ base.upper i) → Nat.ModEq (M : ℕ) a 1 →
      (blocks 0).input = Boundary.empty a → ∀ n : ℕ, 0 < n →
      (∀ j < n, RestLayout C base (blocks j).parked) →
      (∀ j, j + 1 < n → (blocks j).finish ≤ (blocks (j + 1)).start) →
      (∀ j, j + 1 < n → PhaseMatched M (blocks j).parked (blocks (j + 1)).input) →
      let start := (blocks 0).start
      let last := blocks (n - 1)
      let holes := (Finset.range n).biUnion (fun j => (blocks j).holes)
      ∃ (H offset : ℕ),
        start + (H : ℤ) = last.finish ∧ start + (offset : ℤ) = last.dispersalStart ∧
        offset + last.dispersalHeight = H ∧ (M : ℕ) ∣ H ∧ (M : ℕ) ∣ offset ∧
        PositiveBoundaryStage P base.finsetCells (Boundary.empty a) (last.parked.shiftHeight offset) holes start H ∧
        Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (last.parked.inventory M)) =
          finiteRegionCharge P holes := by
  obtain ⟨Cj, hJoin⟩ := exists_positive_spanning_join_uniform_threshold hP
  obtain ⟨Cg, hCg, hGap⟩ := exists_gap_exterior_uniform_threshold hP
  let C := max Cj Cg
  have hjC : Cj ≤ C := le_max_left _ _
  have hgC : Cg ≤ C := le_max_right _ _
  refine ⟨C, hCg.trans_le hgC, ?_⟩
  intro M hM base a blocks ha hBase haPhase hInitial n
  let start := (blocks 0).start
  have hBlock (b : ProtectedPortBlock P M base a) :
      PositiveBoundaryStage P base.finsetCells b.input (b.parked.shiftHeight b.absorptionHeight)
        b.holes b.start b.height := by
    have hFit (p : Site 2) (hp : p ∈ b.emitted.anchors) := (b.absorption.outputFits p hp).1
    have hJ := hJoin M hM a b.emitted b.dispersalInput b.start b.absorptionHeight 0
      (hjC.trans ha) hFit b.absorptionPeriod (dvd_zero _) b.matched
    rw [spanningJoin_eq_joinRegion _ _ _ _ _ hFit, Nat.add_zero] at hJ
    simpa only [ProtectedPortBlock.height, Finset.union_empty] using b.absorption.append b.dispersal hJ
  have hCharge (H offset : ℕ) (T : Boundary a) (X : Finset (Site 3))
      (hH : (M : ℕ) ∣ H) (ho : (M : ℕ) ∣ offset)
      (hStage : PositiveBoundaryStage P base.finsetCells (Boundary.empty a) (T.shiftHeight offset) X start H) :
      Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (T.inventory M)) =
        finiteRegionCharge P X := by
    rw [← T.inventory_shiftHeight_periodic M ho]
    exact protectedOpenStage_inventory_charge hP M hM base hBase haPhase _ X start (blocks 0).startPhase hH hStage
  induction n with
  | zero => intro hn; omega
  | succ n ih =>
    intro hn hLayout hOrder hMatch
    by_cases hn0 : n = 0
    · subst n
      let b := blocks 0
      have h0 : PositiveBoundaryStage P base.finsetCells (Boundary.empty a)
          (b.parked.shiftHeight b.absorptionHeight) b.holes start b.height := by
        have hb := hBlock b
        change b.input = Boundary.empty a at hInitial
        rwa [hInitial] at hb
      refine ⟨b.height, b.absorptionHeight, rfl, rfl, rfl, b.height_period, b.absorptionPeriod, ?_, ?_⟩
      · simpa only [Nat.zero_add, Nat.succ_sub_one, Finset.range_one, Finset.singleton_biUnion, b, start] using h0
      · simpa only [Nat.zero_add, Nat.succ_sub_one, Finset.range_one, Finset.singleton_biUnion, b] using
          hCharge b.height b.absorptionHeight b.parked b.holes b.height_period b.absorptionPeriod h0
    · obtain ⟨H, offset, hEnd, _, _, hH, hOffset, hPrev, _⟩ :=
        ih (Nat.pos_of_ne_zero hn0) (fun j hj => hLayout j (by omega))
          (fun j hj => hOrder j (by omega)) (fun j hj => hMatch j (by omega))
      let prev := blocks (n - 1)
      let next := blocks n
      let gap := (next.start - prev.finish).toNat
      let X := (Finset.range n).biUnion (fun j => (blocks j).holes)
      have hStep : n - 1 + 1 = n := by omega
      have hBefore : prev.finish ≤ next.start := by simpa only [hStep] using hOrder (n - 1) (by omega)
      have hGapCast : (gap : ℤ) = next.start - prev.finish := Int.toNat_of_nonneg (sub_nonneg.mpr hBefore)
      have hGapPer : (M : ℕ) ∣ gap := by
        apply Int.natCast_dvd_natCast.mp
        rw [hGapCast]
        exact dvd_sub (Int.modEq_zero_iff_dvd.mp next.startPhase) (Int.modEq_zero_iff_dvd.mp prev.finish_phase)
      have hNextStart : start + ((H + gap : ℕ) : ℤ) = next.start := by
        change start + (H : ℤ) = prev.finish at hEnd
        push_cast
        omega
      let parked := prev.parked.shiftHeight offset
      have hPrev' : PositiveBoundaryStage P base.finsetCells (Boundary.empty a) parked X start H := hPrev
      have hRest : RestLayout Cg base parked :=
        ((hLayout (n - 1) (by omega)).mono hgC).shiftHeight offset
      have hG := hGap M hM a base parked (start + (H : ℤ)) gap (hgC.trans ha) hRest hGapPer
      have hLeft := hPrev'.extendRestingGap hG
      have hRight : PositiveBoundaryStage P base.finsetCells next.input
          (next.parked.shiftHeight next.absorptionHeight) next.holes (start + ((H + gap : ℕ) : ℤ)) next.height := by
        rw [hNextStart]
        exact hBlock next
      have hPM : PhaseMatched M prev.parked next.input := by simpa only [hStep] using hMatch (n - 1) (by omega)
      have hPM' : PhaseMatched M parked next.input := hPM.shiftHeight_left hOffset
      have hParked (p : Site 2) (hp : p ∈ parked.anchors) := (hLeft.outputFits p hp).1
      have hJ := hJoin M hM a parked next.input start (H + gap) 0 (hjC.trans ha) hParked
        (dvd_add hH hGapPer) (dvd_zero _) hPM'
      rw [spanningJoin_eq_joinRegion _ _ _ _ _ hParked, Nat.add_zero] at hJ
      have hNew := hLeft.append hRight hJ
      rw [Boundary.shiftHeight_add] at hNew
      let H' := H + gap + next.height
      let offset' := H + gap + next.absorptionHeight
      have hHp : (M : ℕ) ∣ H' := dvd_add (dvd_add hH hGapPer) next.height_period
      have hOp : (M : ℕ) ∣ offset' := dvd_add (dvd_add hH hGapPer) next.absorptionPeriod
      have hAbs : start + (offset' : ℤ) = next.dispersalStart := by
        simp only [offset', Nat.cast_add, ProtectedPortBlock.dispersalStart, ← hNextStart, add_assoc]
      have hFinal : start + (H' : ℤ) = next.finish := by
        simp only [H', Nat.cast_add, ProtectedPortBlock.finish, ← hNextStart, add_assoc]
      have hWidth : offset' + next.dispersalHeight = H' := by
        simp [offset', H', ProtectedPortBlock.height, Nat.add_assoc]
      have hHoles : (Finset.range (n + 1)).biUnion (fun j => (blocks j).holes) = X ∪ next.holes := by
        rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
      rw [hHoles]
      exact ⟨H', offset', hFinal, hAbs, hWidth, hHp, hOp, hNew,
        hCharge H' offset' next.parked (X ∪ next.holes) hHp hOp hNew⟩

/-- The chronological physical schedule supplies all the resting gaps.
Each block keeps the original hole set and uses only its reserved duration
for the supplied dispersal. -/
theorem exists_scheduledProtectedPortMovie_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ))
      (base : HalfOpenLatticeBox 2) (a : ℕ) (blocks : ℕ → ProtectedPortBlock P M base a)
      {ι : Type} [DecidableEq ι] (events : Finset ι) (clusters : Finset (Finset ι))
      (ordered : List (Finset ι)) (F : ι → HalfOpenLatticeBox 2) (level : ι → ℤ)
      (depth : ι → ℕ) (padding : ℕ) (work : ℕ → ℕ) (bottomHoles : Finset (Site 3)),
      let hull := fun D => eventPhysicalHull (fun p => sidePortEvent (level p) (depth p)) D
      let band := fun D => sidePortWorkInterval M padding work (hull D)
      let absorption := fun D => sidePortAbsorptionInterval M padding (hull D)
      let clusterAt := fun j => ordered.getD j ∅
      C ≤ a → Nat.ModEq (M : ℕ) a 1 → (blocks 0).input = Boundary.empty a →
      (blocks 0).holes = bottomHoles →
      IsEventPartition events clusters → ordered.toFinset = clusters →
      ordered.Pairwise (fun D E => (band D).upper < (band E).lower) →
      (∀ D ∈ clusters, (blocks 0).finish ≤ (band D).lower) →
      (∀ j < ordered.length, (blocks (j + 1)).start = (absorption (clusterAt j)).lower ∧
        (blocks (j + 1)).absorptionHeight = (absorption (clusterAt j)).width ∧
        (blocks (j + 1)).dispersalHeight ≤ work (hull (clusterAt j)).width ∧
        (blocks (j + 1)).holes = absoluteSidePortHoles (clusterAt j) F level depth) →
      (∀ j ≤ ordered.length, RestLayout C base (blocks j).parked) →
      (∀ j < ordered.length, PhaseMatched M (blocks j).parked (blocks (j + 1)).input) →
      let start := (blocks 0).start
      let last := blocks ordered.length
      let holes := bottomHoles ∪ absoluteSidePortHoles events F level depth
      ∃ H offset : ℕ, start + (H : ℤ) = last.finish ∧ start + (offset : ℤ) = last.dispersalStart ∧
        offset + last.dispersalHeight = H ∧ (M : ℕ) ∣ H ∧ (M : ℕ) ∣ offset ∧
        PositiveBoundaryStage P base.finsetCells (Boundary.empty a) (last.parked.shiftHeight offset) holes start H ∧
        Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (last.parked.inventory M)) =
          finiteRegionCharge P holes := by
  obtain ⟨C, hC, hMovie⟩ := exists_protectedPortMovie_uniform_threshold hP
  refine ⟨C, hC, ?_⟩
  intro M hM base a blocks ι inst events clusters ordered F level depth padding work bottomHoles
  dsimp only
  intro ha haPhase hInput hBottom hPart hEnumeration hList hBefore hBlocks hLayout hMatch
  let hull (D : Finset ι) := eventPhysicalHull (fun p => sidePortEvent (level p) (depth p)) D
  let band (D : Finset ι) := sidePortWorkInterval M padding work (hull D)
  let clusterAt (j : ℕ) := ordered.getD j ∅
  have hMem (j : ℕ) (hj : j < ordered.length) : clusterAt j ∈ clusters := by
    rw [← hEnumeration]
    exact List.mem_toFinset.mpr (List.mem_iff_getElem.mpr ⟨j, hj, (List.getD_eq_getElem _ _ hj).symm⟩)
  have hOrder (j : ℕ) (hj : j + 1 < ordered.length + 1) :
      (blocks j).finish ≤ (blocks (j + 1)).start := by
    cases j with
    | zero =>
      have h := hBefore (clusterAt 0) (hMem 0 (by omega))
      obtain ⟨hl, _⟩ := sidePortAbsorptionInterval_reserved_work M padding work (hull (clusterAt 0))
      rw [(hBlocks 0 (by omega)).1, hl]
      exact h
    | succ j =>
      have hj' : j < ordered.length := by omega
      have hj'' : j + 1 < ordered.length := by omega
      obtain ⟨hs, hh, hd, _⟩ := hBlocks j hj'
      have hFinish := (blocks (j + 1)).finish_le_workInterval padding work (hull (clusterAt j)) hs hh hd
      have hSeparated : (band (clusterAt j)).upper < (band (clusterAt (j + 1))).lower := by
        change (band (ordered.getD j ∅)).upper < (band (ordered.getD (j + 1) ∅)).lower
        rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hj'']
        exact List.pairwise_iff_getElem.mp hList j (j + 1) hj' hj'' (by omega)
      have hS := (hBlocks (j + 1) hj'').1
      obtain ⟨hl, _⟩ := sidePortAbsorptionInterval_reserved_work M padding work (hull (clusterAt (j + 1)))
      rw [hS, hl]
      exact hFinish.trans hSeparated.le
  have hHoles : (Finset.range (ordered.length + 1)).biUnion (fun j => (blocks j).holes) =
      bottomHoles ∪ absoluteSidePortHoles events F level depth := by
    rw [← hPart.absoluteSidePortHoles F level depth]
    ext u
    constructor
    · intro hu
      obtain ⟨j, hj, hu⟩ := Finset.mem_biUnion.mp hu
      have hj' := Finset.mem_range.mp hj
      cases j with
      | zero => exact Finset.mem_union_left _ (hBottom ▸ hu)
      | succ j =>
        have hj'' : j < ordered.length := by omega
        have he := (hBlocks j hj'').2.2.2
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨clusterAt j, hMem j hj'', he ▸ hu⟩)
    · intro hu
      rcases Finset.mem_union.mp hu with hu | hu
      · exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (by omega), hBottom.symm ▸ hu⟩
      · obtain ⟨D, hD, hu⟩ := Finset.mem_biUnion.mp hu
        have hD' : D ∈ ordered := List.mem_toFinset.mp (hEnumeration.symm ▸ hD)
        obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hD'
        have he' : clusterAt j = D := (List.getD_eq_getElem _ _ hj).trans he
        have hh := ((hBlocks j hj).2.2.2).trans (congrArg (fun E => absoluteSidePortHoles E F level depth) he')
        exact Finset.mem_biUnion.mpr ⟨j + 1, Finset.mem_range.mpr (by omega), hh.symm ▸ hu⟩
  have hBase (i : Fin 2) : base.lower i ≤ base.upper i := by
    have h := (hLayout 0 (Nat.zero_le _)).baseThick i
    have hC' := Int.natCast_nonneg C
    omega
  have h := hMovie M hM base a blocks ha hBase haPhase hInput (ordered.length + 1) (by omega)
    (fun j hj => hLayout j (by omega)) hOrder (fun j hj => hMatch j (by omega))
  rw [hHoles] at h
  simpa only [Nat.add_sub_cancel] using h

/-- The lower movie and the terminal cap prescribe the same charge for
the bridge when the original punctured region has zero charge. -/
theorem protectedPortMovie_charge_demand {P : Finset (Box 3)} {a H preceding t : ℕ}
    {M : ℕ+} {base : Finset (Site 2)} {start : ℤ}
    {S T : Boundary a} {lowerHoles topHoles : Finset (Site 3)}
    (hLower : PositiveBoundaryStage P base (Boundary.empty a) S lowerHoles start H)
    (hTop : PositiveBoundaryStage P base T (Boundary.empty a) topHoles (start + (preceding : ℤ)) t)
    (hBefore : H ≤ preceding)
    (hLowerCharge : Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (S.inventory M)) =
      finiteRegionCharge P lowerHoles)
    (hTopCharge : Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (T.inventory M)) =
      finiteRegionCharge P (tailPrismCells start (preceding + t) base) - finiteRegionCharge P topHoles)
    (hZero : finiteRegionCharge P (tailPrismCells start (preceding + t) base \ (lowerHoles ∪ topHoles)) = 0) :
    Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (S.inventory M)) =
      Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (T.inventory M)) := by
  let whole := tailPrismCells start (preceding + t) base
  obtain ⟨hd, he⟩ := tailPrismCells_append base start preceding t
  have hlo := hLower.extraSubset.trans (tailPrismCells_height_mono start base hBefore)
  have htop := hTop.extraSubset
  have hD := hd.mono hlo htop
  have hSub : lowerHoles ∪ topHoles ⊆ whole := by
    change lowerHoles ∪ topHoles ⊆ tailPrismCells start (preceding + t) base
    rw [← he]
    exact Finset.union_subset (hlo.trans Finset.subset_union_left) (htop.trans Finset.subset_union_right)
  have hQ := finiteRegionCharge_sdiff_of_subset P whole (lowerHoles ∪ topHoles) hSub
  rw [hZero, finiteRegionCharge_union _ _ _ hD] at hQ
  have hQ' := sub_eq_zero.mp hQ.symm
  change finiteRegionCharge P (tailPrismCells start (preceding + t) base) = _ at hQ'
  rw [hLowerCharge, hTopCharge, hQ', add_sub_cancel_right]

/-- Fill the remaining periodic rest gap, append a supplied positive
bridge, and close the empty-output terminal stage. -/
theorem exists_finish_protectedPortMovie_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ))
      (base : HalfOpenLatticeBox 2) (a : ℕ) (start : ℤ) (H offset G K t : ℕ)
      (parked bridgeIn bridgeOut capIn : Boundary a) (lowerHoles topHoles : Finset (Site 3)),
      C ≤ a → RestLayout C base parked → (M : ℕ) ∣ H → (M : ℕ) ∣ offset → (M : ℕ) ∣ G → (M : ℕ) ∣ K →
      PhaseMatched M parked bridgeIn → PhaseMatched M bridgeOut capIn →
      PositiveBoundaryStage P base.finsetCells (Boundary.empty a) (parked.shiftHeight offset)
        lowerHoles start H →
      PositiveBoundaryStage P base.finsetCells bridgeIn bridgeOut ∅ (start + ((H + G : ℕ) : ℤ)) K →
      PositiveBoundaryStage P base.finsetCells capIn (Boundary.empty a) topHoles
        (start + ((H + G + K : ℕ) : ℤ)) t →
      FiniteRegionTiling P (tailPrismCells start (H + G + K + t) base.finsetCells \ (lowerHoles ∪ topHoles)) := by
  obtain ⟨Cj, hJoin⟩ := exists_positive_spanning_join_uniform_threshold hP
  obtain ⟨Cg, hCg, hGap⟩ := exists_gap_exterior_uniform_threshold hP
  obtain ⟨Cf, hFinal⟩ := exists_finalize_boundarySchedule_uniform_threshold hP
  let C := max Cj (max Cg Cf)
  have hjC : Cj ≤ C := le_max_left _ _
  have hgC : Cg ≤ C := (le_max_left _ _ : Cg ≤ max Cg Cf).trans (le_max_right _ _)
  have hfC : Cf ≤ C := (le_max_right _ _ : Cf ≤ max Cg Cf).trans (le_max_right _ _)
  refine ⟨C, hCg.trans_le hgC, ?_⟩
  intro M hM base a start H offset G K t parked bridgeIn bridgeOut capIn lowerHoles topHoles
    ha hRest hH hOffset hG hK hPhaseBridge hPhaseCap hLower hBridge hCap
  let S := parked.shiftHeight offset
  have hLayout : RestLayout Cg base S := (hRest.mono hgC).shiftHeight offset
  have hExterior := hGap M hM a base S (start + (H : ℤ)) G (hgC.trans ha) hLayout hG
  have hExtended := hLower.extendRestingGap hExterior
  have hFit (p : Site 2) (hp : p ∈ S.anchors) := (hExtended.outputFits p hp).1
  have hTime : (M : ℕ) ∣ H + G := dvd_add hH hG
  have hJ := hJoin M hM a S bridgeIn start (H + G) 0 (hjC.trans ha) hFit
    hTime (dvd_zero _) (hPhaseBridge.shiftHeight_left hOffset)
  rw [spanningJoin_eq_joinRegion _ _ _ _ _ hFit, Nat.add_zero] at hJ
  have hLower' : PositiveBoundaryStage P base.finsetCells (Boundary.empty a)
      (bridgeOut.shiftHeight (H + G)) lowerHoles start (H + G + K) := by
    simpa only [Finset.union_empty] using hExtended.append hBridge hJ
  exact hFinal M hM a base.finsetCells start (H + G + K) t (bridgeOut.shiftHeight (H + G))
    capIn lowerHoles topHoles (hfC.trans ha) (dvd_add hTime hK) (hPhaseCap.shiftHeight_left hTime)
    hLower' hCap

end ContinuousRectangleTilings


