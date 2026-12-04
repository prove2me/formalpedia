-- Prove2me | solution 1 for ContinuousRectangleTilings.ProjectedArray.BilateralMachineUnaryParking.exists_uniform_collectorBridges
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:17:56.759436+00:00
-- url     : https://prove2.me/submissions/7f8af5f3-5c27-4358-9689-38fa05497580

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
import Mathlib.Algebra.MonoidAlgebra.Lift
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
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_ed.hex_4d.Def_RectangleTilingsTwoAxisBands
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_91.hex_80.Def_RectangleTilingsTransverseStreamParking
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_54.hex_e8.Def_RectangleTilingsUnaryParkingChargeLedger
import Definitions.hex_1d.hex_e3.Def_RectangleTilingsUnaryParkedCollectorArrivals
import Definitions.hex_04.hex_ad.Def_RectangleTilingsForwardUnaryParkingCharge
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_a8.hex_db.Def_RectangleTilingsBackwardUnaryParkingCharge
import Definitions.hex_93.hex_f3.Def_RectangleTilingsParkedCollectorSpatialCatalogue
import Definitions.hex_e3.hex_bc.Def_RectangleTilingsBilateralMachineCollectorBridges
import Definitions.hex_b4.hex_2d.Def_RectangleTilingsUnaryParkingTemporalBounds
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_5f.hex_bd.Def_RectangleTilingsPhaseGroupedActiveSources
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_4d.hex_ee.Def_RectangleTilingsOrientedUnaryParkingPlan
import Definitions.hex_f3.hex_5d.Def_RectangleTilingsOrientedParkedArrivals
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_44.hex_51.Def_RectangleTilingsMachineRecodingTiming
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_fa.hex_a2.Def_RectangleTilingsUnaryParkingOrder
import Definitions.hex_10.hex_14.Def_RectangleTilingsUnaryParkingAssembly
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_fc.hex_17.Def_RectangleTilingsTerminalStreamCharge
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_65.hex_1c.Def_RectangleTilingsBoundaryRecoderBridgePads
import Definitions.hex_bb.hex_55.Def_RectangleTilingsBilateralMachineUnaryParking
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_84.hex_a1.Def_RectangleTilingsActualConstructedCollectorPhase
import Theorems.hex_c4.hex_15.Thm_ContinuousRectangleTilings_FixedRunParking_UnaryParkingConnectors_exists_uniform_chargedBackwardArrivals_at_literalCollectorPhaseSlots

/-! Positively fill literal phase-matched stream joins across a movie cut. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

/-- Two periodic directions allow a straight stream to join through
any periodic length, including zero. Only the other two widths need
the positive planar threshold. -/
theorem TwoAxisCondition.exists_originalStreamJoin_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie normal : Fin 4) (hne : normal ≠ movie) :
    ∃ minimum : ℕ, 0 < minimum ∧
      ∀ (M : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) (F : HalfOpenLatticeBox 3),
      (∀ j, F.lower j ≤ F.upper j) →
      (∀ j, movie.succAbove j ≠ normal → (minimum : ℤ) ≤ F.upper j - F.lower j) →
      (∀ j, movie.succAbove j = normal → (M : ℤ) ∣ F.upper j - F.lower j) →
      ∀ (start : ℤ) (height before after : ℕ), before ≤ height →
      M ∣ height → Nat.ModEq M before after →
      let oldTail := extrudedRegion movie (start + (before : ℤ)) (height - before) F.finsetCells
      let nextPrefix := extrudedRegion movie (start + (height : ℤ)) after F.finsetCells
      Disjoint oldTail nextPrefix ∧ FiniteRegionTiling P (oldTail ∪ nextPrefix) := by
  have hComplement : ∀ i j : Fin 4, i ≠ j →
      ∃ a b : Fin 4, a ≠ b ∧ a ≠ i ∧ a ≠ j ∧ b ≠ i ∧ b ≠ j ∧
        ∀ k : Fin 4, k ≠ a → k ≠ b → k = i ∨ k = j := by decide
  obtain ⟨a, b, hab, haM, haN, hbM, hbN, hRest⟩ := hComplement movie normal hne.symm
  obtain ⟨cutoff, fill⟩ := hP.exists_twoAxisBandTiling_threshold hab
  let minimum := cutoff + 1
  refine ⟨minimum, Nat.succ_pos _, ?_⟩
  intro M hM F hF hWide hNormal start height before after hFit hHeight hPhase oldTail nextPrefix
  let len := height - before + after
  have hPeriod : M ∣ len := phaseCorrect_join_length_dvd M height before after hFit hHeight hPhase
  let t := start + (before : ℤ)
  let B := extrudedBox movie t len F
  have hCut : t + ((height - before : ℕ) : ℤ) = start + (height : ℤ) := by
    dsimp only [t]
    rw [Nat.cast_sub hFit]
    ring
  have hJoin := extrudedRegion_append movie F.finsetCells t (height - before) after
  rw [hCut] at hJoin
  refine ⟨hJoin.1, ?_⟩
  change FiniteRegionTiling P
    (extrudedRegion movie t (height - before) F.finsetCells ∪ extrudedRegion movie (start + (height : ℤ)) after F.finsetCells)
  rw [hJoin.2, extrudedRegion_box]
  have hW (k : Fin 4) (hm : k ≠ movie) (hn : k ≠ normal) : (cutoff : ℤ) ≤ B.upper k - B.lower k := by
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hm
    change (cutoff : ℤ) ≤ (extrudedBox movie t len F).upper (movie.succAbove j) -
      (extrudedBox movie t len F).lower (movie.succAbove j)
    rw [extrudedBox_transverse_upper, extrudedBox_transverse_lower]
    exact (Int.ofNat_le.mpr (Nat.le_succ cutoff)).trans (hWide j hn)
  have hOrd (j : Fin 4) : B.lower j ≤ B.upper j := by
    obtain he | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · subst j
      simp [B]
    · simpa only [B, extrudedBox_transverse_lower, extrudedBox_transverse_upper] using hF k
  have hMDiv : (M : ℤ) ∣ B.upper movie - B.lower movie := by
    simpa only [B, extrudedBox_normal_lower, extrudedBox_normal_upper, add_sub_cancel_left] using
      Int.natCast_dvd_natCast.mpr hPeriod
  have hNDiv : (M : ℤ) ∣ B.upper normal - B.lower normal := by
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
    rw [← hj]
    simpa only [B, extrudedBox_transverse_lower, extrudedBox_transverse_upper] using hNormal j hj
  apply fill B (hW a haM haN) (hW b hbM hbN) hOrd
  intro R hR k hk hkb
  exact (Int.natCast_dvd_natCast.mpr (hM R hR k)).trans
    ((hRest k hk hkb).elim (fun h => h.symm ▸ hMDiv) (fun h => h.symm ▸ hNDiv))

end ContinuousRectangleTilings

end

/-! Straight continuations through the phases preceding or following a recoding. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace ContinuousRectangleTilings






/-- An output clip, a periodic middle gap and the complementary input
clip form one literal positively tiled lane. -/
theorem TwoAxisCondition.exists_streamClipBridge_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie normal : Fin 4) (hne : normal ≠ movie) :
    ∃ minimum : ℕ, 0 < minimum ∧
      ∀ (M : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) (F : HalfOpenLatticeBox 3),
        (∀ j, F.lower j ≤ F.upper j) →
        (∀ j, movie.succAbove j ≠ normal → (minimum : ℤ) ≤ F.upper j - F.lower j) →
        (∀ j, movie.succAbove j = normal → (M : ℤ) ∣ F.upper j - F.lower j) →
        ∀ (face : ℤ) (before gap after : ℕ), M ∣ gap → M ∣ before + after →
        let old := extrudedRegion movie (face - (before : ℤ)) before F.finsetCells
        let middle := extrudedRegion movie face gap F.finsetCells
        let next := extrudedRegion movie (face + (gap : ℤ)) after F.finsetCells
        Disjoint old middle ∧ Disjoint (old ∪ middle) next ∧
          FiniteRegionTiling P ((old ∪ middle) ∪ next) := by
  obtain ⟨minimum, hMin, fill⟩ := hP.exists_originalStreamJoin_four movie normal hne
  refine ⟨minimum, hMin, ?_⟩
  intro M hM F hF hWide hPer face before gap after hGap hSum old middle next
  let start := face - (before : ℤ)
  have hA := extrudedRegion_append movie F.finsetCells start before gap
  have hB := extrudedRegion_append movie F.finsetCells start (before + gap) after
  have hCut₁ : start + (before : ℤ) = face := by dsimp only [start]; ring
  have hCut₂ : start + ((before + gap : ℕ) : ℤ) = face + (gap : ℤ) := by
    rw [Nat.cast_add, ← add_assoc, hCut₁]
  rw [hCut₁] at hA
  rw [hCut₂, ← hA.2] at hB
  refine ⟨hA.1, hB.1, ?_⟩
  change FiniteRegionTiling P
    ((extrudedRegion movie start before F.finsetCells ∪ extrudedRegion movie face gap F.finsetCells) ∪
      extrudedRegion movie (face + (gap : ℤ)) after F.finsetCells)
  rw [hB.2]
  have hDiv : M ∣ (before + gap) + after := by
    rw [show (before + gap) + after = (before + after) + gap by omega]
    exact dvd_add hSum hGap
  have h := (fill M hM F hF hWide hPer start ((before + gap) + after) 0 0 (Nat.zero_le _)
    hDiv (Nat.ModEq.refl _)).2
  have hEmpty (s : ℤ) : extrudedRegion movie s 0 F.finsetCells = ∅ := by
    ext u
    rw [mem_extrudedRegion]
    simp only [Nat.cast_zero, add_zero, Finset.notMem_empty, iff_false]
    rintro ⟨lo, hi, _⟩
    omega
  simpa only [Nat.cast_zero, add_zero, Nat.sub_zero, hEmpty, Finset.union_empty] using h

end ContinuousRectangleTilings

end

/-! One actual continuously reserved stream span between two exposed ports. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings



namespace StraightMovieBridge

variable {M : ℕ+} {movie : Fin 4}

















theorem exists_uniform_positive {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ minimum : ℕ, 0 < minimum ∧
      ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (X : StraightMovieBridge M movie),
      (∀ j ≠ X.outgoing.normal, (minimum : ℤ) ≤ X.outgoing.footprint.upper j - X.outgoing.footprint.lower j) →
        FiniteRegionTiling P X.cells := by
  let localFill (j : Fin 3) := hP.exists_streamClipBridge_four movie (movie.succAbove j) (Fin.succAbove_ne _ _)
  let minimum : ℕ := (Finset.univ.sup fun j => (localFill j).choose) + 1
  refine ⟨minimum, Nat.succ_pos _, ?_⟩
  intro M hM X hWide
  let normal := X.outgoing.normal
  have hBound : ((localFill normal).choose : ℤ) ≤ (minimum : ℤ) :=
    Int.ofNat_le.mpr ((Finset.le_sup (f := fun j => (localFill j).choose)
      (Finset.mem_univ normal)).trans (Nat.le_succ _))
  have hWide' (j : Fin 3) (hj : movie.succAbove j ≠ movie.succAbove normal) :
      ((localFill normal).choose : ℤ) ≤ X.outgoing.footprint.upper j - X.outgoing.footprint.lower j :=
    hBound.trans (hWide j (fun h => hj (congrArg movie.succAbove h)))
  have hPer (j : Fin 3) (hj : movie.succAbove j = movie.succAbove normal) :
      (M : ℤ) ∣ X.outgoing.footprint.upper j - X.outgoing.footprint.lower j := by
    have he : j = X.outgoing.normal := Fin.succAbove_right_injective hj
    simpa only [he] using X.outgoing.periodic
  have h := (localFill normal).choose_spec.2 M hM X.outgoing.footprint X.outgoing.ordered
    hWide' hPer X.cut X.outgoing.width X.gap X.arrivalWidth X.gap_dvd X.widths
  have hStart : X.cut - (X.outgoing.width : ℤ) = X.outgoing.start := by unfold cut; ring
  have hArrive : X.cut + (X.gap : ℤ) = X.arrival := by rw [X.gap_cast]; ring
  have hTile := h.2.2
  rw [hStart, hArrive] at hTile
  exact hTile










end StraightMovieBridge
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









theorem normalSupport (R : FixedRunParking M movie ambient I source J obstacle gap margin)
    (p : ι) (hp : p ∈ I) :
    (R.parked p).normalStart = (source p).normalStart ∧
      (R.parked p).normalLength = (source p).normalLength :=
  ⟨(source p).translateFootprint_normalStart _ (R.normal_fixed p hp),
    (source p).translateFootprint_normalLength _⟩

theorem parked_width (R : FixedRunParking M movie ambient I source J obstacle gap margin)
    (p : ι) (j : Fin 3) :
    (R.parked p).footprint.upper j - (R.parked p).footprint.lower j =
      (source p).footprint.upper j - (source p).footprint.lower j := by
  change R.shift p j + (source p).footprint.upper j - (R.shift p j + (source p).footprint.lower j) = _
  ring





end FixedRunParking
end ContinuousRectangleTilings

end

/-! The actual outgoing parked source has the exact original charge.
The complementary arrival at the other end has the opposite charge. -/

set_option autoImplicit false
set_option maxHeartbeats 5700000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

open StraightMovieBridge
open scoped Classical

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish arrival : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
  (D : UnaryParkingConnectors (P := P) R C hCount arrival minWidth)



theorem parked_arrival_normalSupport (p : ↥I) :
    (D.Y p).incoming.phaseGroup = (source p.val).phaseGroup ∧
    (D.Y p).incoming.normalStart = (source p.val).normalStart ∧
    (D.Y p).incoming.normalLength = (source p.val).normalLength := by
  rw [D.parkedExact p]
  obtain ⟨hStart, hLength⟩ := R.normalSupport p.val p.property
  refine ⟨?_, hStart, hLength⟩
  exact PeriodicMovieClip.phaseGroup_congr_normal rfl hStart

end ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

end

/-! Parked sources may wait for their own exact collector slot. The
extension keeps the prior parking reserve and original source charge. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

namespace StraightMovieBridge

variable {M : ℕ+} {movie : Fin 4}





end StraightMovieBridge

namespace FixedRunParking.UnaryParkingConnectors

open StraightMovieBridge

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}

theorem exists_uniform_parkedCollectorArrivals
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    : ∃ transverse : ℕ, 0 < transverse ∧
    ∀ {ι κ : Type}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
  (D : UnaryParkingConnectors (P := P) R C hCount finish minWidth),
    ∀ (receive : CollectorPhaseGroup M → ℤ),
    (∀ group, finish ≤ receive group) →
    (∀ group, finish ≡ receive group [ZMOD (M : ℤ)]) →
    (∀ p ∈ I, ∀ j ≠ (source p).normal,
      (transverse : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j) →
    ∃ Y : ↥I → StraightMovieBridge M movie,
      (∀ p, (Y p).outgoing = (D.Y p).outgoing ∧ (Y p).arrivalWidth = D.finalWidth p ∧
        (Y p).arrival = receive ((source p.val).phaseGroup) ∧
        (Y p).incoming.phaseGroup = (source p.val).phaseGroup ∧
        (Y p).incoming.normalStart = (source p.val).normalStart ∧
        (Y p).incoming.normalLength = (source p.val).normalLength ∧
        FiniteRegionTiling P (Y p).cells ∧ finiteRegionCharge P (source p.val).movieCells +
          finiteRegionCharge P (Y p).incoming.movieCells = 0) ∧
      ((Finset.univ.biUnion fun p => (Y p).cells).filter (fun u => u movie < finish)) =
        (Finset.univ.biUnion fun p => (D.Y p).cells).filter (fun u => u movie < finish) := by
  obtain ⟨transverse, hTransverse, bridgeFill⟩ := StraightMovieBridge.exists_uniform_positive hP movie
  refine ⟨transverse, hTransverse, ?_⟩
  intro ι κ ambient I source J obstacle gap margin start finish R C hCount minWidth D receive hLater hPhase hSource
  have hArrive (p : ↥I) : (D.Y p).arrival = finish :=
    congrArg PeriodicMovieClip.start (D.parkedExact p)
  let Y (p : ↥I) :=
    (D.Y p).withLaterArrival (receive ((source p.val).phaseGroup))
      ((hArrive p).symm ▸ hLater ((source p.val).phaseGroup))
      ((hArrive p).symm ▸ hPhase ((source p.val).phaseGroup))
  have hOut (p : ↥I) : (Y p).outgoing = (D.Y p).outgoing := rfl
  have hW (p : ↥I) : (Y p).arrivalWidth = D.finalWidth p :=
    congrArg PeriodicMovieClip.width (D.parkedExact p)
  refine ⟨Y, ?_, ?_⟩
  · intro p
    have hN := D.parked_arrival_normalSupport p
    have hBounds : (Y p).incoming.phaseGroup = (source p.val).phaseGroup ∧
        (Y p).incoming.normalStart = (source p.val).normalStart ∧
        (Y p).incoming.normalLength = (source p.val).normalLength := hN
    have hC := (Y p).endpoint_charges_zero hP hM
    rw [hOut p, (D.exact_parked_charges hP hM p).1] at hC
    refine ⟨hOut p, hW p, rfl, hBounds.1, hBounds.2.1, hBounds.2.2, ?_, hC⟩
    apply bridgeFill M hM (Y p)
    rw [hOut p, D.departingExact p]
    intro j hj
    change (transverse : ℤ) ≤ (R.parked p.val).footprint.upper j - (R.parked p.val).footprint.lower j
    rw [R.parked_width p.val j]
    exact hSource p.val p.property j hj
  · rw [Finset.filter_biUnion, Finset.filter_biUnion]
    apply Finset.biUnion_congr rfl
    intro p _
    exact (D.Y p).withLaterArrival_before _ _ _ _ (hArrive p).symm.le

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
  (D : UnaryParkingConnectors (P := P) R C hCount finish minWidth)




end FixedRunParking.UnaryParkingConnectors
end ContinuousRectangleTilings

end

/-! Move spatial catalogue readback to the actual original unary source
keys and charged arrival bridges. Only footprint and phase are used, so the
true per-port complementary movie widths and timestamps remain unrestricted. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section
namespace ContinuousRectangleTilings
open scoped Classical





theorem FixedRunParking.collector_phase_preserved
    {ι κ : Type} {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
    {I : Finset ι} {source : ι → PeriodicMovieClip M movie} {J : Finset κ}
    {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ}
    (R : FixedRunParking M movie A I source J obstacle gap margin) (p : ι) (hp : p ∈ I) :
    (R.parked p).phaseGroup = (source p).phaseGroup :=
  PeriodicMovieClip.phaseGroup_congr_normal rfl (R.normalSupport p hp).1

end ContinuousRectangleTilings

end

/-! Keep the fixed collector-terminal width and the original source
identity when installing the forward parked arrivals. Movie orientation
is undone at the actual source set, including the reflected event case.
-/

set_option autoImplicit false
set_option maxHeartbeats 5300000
noncomputable section

namespace ContinuousRectangleTilings
open scoped Classical

namespace ProjectedArray.LiteralMoviePorts



end ProjectedArray.LiteralMoviePorts

namespace FixedRunParking.UnaryParkingConnectors

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}

theorem exists_uniform_chargedForwardArrivals_at_literalCollectorPhaseSlots
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ transverse : ℕ, 0 < transverse ∧
    ∀ {ι κ : Type}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
  (D : UnaryParkingConnectors (P := P) R C hCount finish minWidth),
    ∀ {left right : ℤ} (K : LiteralMovieChronology left right M),
    K.count = 3 * (M : ℕ) → finish ≤ left → finish ≡ left [ZMOD (M : ℤ)] →
    (∀ k < K.count, minWidth + (M : ℕ) ≤ (K.cell k).width) →
    (∀ p ∈ I, ∀ j ≠ (source p).normal,
      (transverse : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j) →
    ∃ Y : ↥I → StraightMovieBridge M movie,
      (∀ p,
        let k := (collectorPhaseIndex M (Y p).incoming.phaseGroup).val
        (Y p).outgoing = (D.Y p).outgoing ∧ (Y p).cut ≤ left ∧
        (Y p).arrival = (K.cell k).lower ∧ (Y p).arrivalWidth = D.finalWidth p ∧
        (Y p).arrivalWidth ≤ (K.cell k).width ∧
        (Y p).incoming.phaseGroup = (source p.val).phaseGroup ∧
        (Y p).incoming.normalStart = (source p.val).normalStart ∧
        (Y p).incoming.normalLength = (source p.val).normalLength ∧
        (Y p).incoming.footprint = (R.parked p.val).footprint ∧
        FiniteRegionTiling P (Y p).cells ∧
        finiteRegionCharge P (source p.val).movieCells + finiteRegionCharge P (Y p).incoming.movieCells = 0) ∧
      ((Finset.univ.biUnion fun p => (Y p).cells).filter (fun u => u movie < finish)) =
        (Finset.univ.biUnion fun p => (D.Y p).cells).filter (fun u => u movie < finish) := by
  obtain ⟨transverse, hT, place⟩ := exists_uniform_parkedCollectorArrivals (movie := movie) hP hM
  refine ⟨transverse, hT, ?_⟩
  intro ι κ ambient I source J obstacle gap margin start finish R C hCount minWidth D left right K hK hLeft hLeftPhase hWidth hSource
  have place := place D
  let idx (r : CollectorPhaseGroup M) := (collectorPhaseIndex M r).val
  let atSlot (r : CollectorPhaseGroup M) := (K.cell (idx r)).lower
  have hIndex (r : CollectorPhaseGroup M) : idx r < K.count := hK.symm ▸ (collectorPhaseIndex M r).isLt
  have hTime (r : CollectorPhaseGroup M) : finish ≤ atSlot r := hLeft.trans (K.cell_bounds (hIndex r)).1
  have hPhase (r : CollectorPhaseGroup M) : finish ≡ atSlot r [ZMOD (M : ℤ)] := by
    have h := K.phase (idx r) (hIndex r).le
    rw [← K.cell_lower (hIndex r)] at h
    exact hLeftPhase.trans h.symm
  obtain ⟨Y, hY, hRead⟩ := place atSlot hTime hPhase hSource
  refine ⟨Y, ?_, hRead⟩
  intro p k
  obtain ⟨hOut, hFix, har, hg, hs, hn, hPositive, hCharge⟩ := hY p
  have hExactly : k = idx ((source p.val).phaseGroup) := congrArg idx hg
  have hCut := (D.afterCut p).trans_le
    ((C.cell_bounds (index (C := C) (hCount := hCount) p).isLt).2.trans hLeft)
  have hCutEq : (Y p).cut = (D.Y p).cut := by simp only [StraightMovieBridge.cut, hOut]
  refine ⟨hOut, hCutEq.symm ▸ hCut, ?_, hFix, ?_, hg, hs, hn, ?_, hPositive, hCharge⟩
  · rw [hExactly]
    exact har
  · rw [hExactly, hFix]
    exact (D.widths p).2.2.2.2.2.le.trans (hWidth _ (hIndex _))
  · change (Y p).outgoing.footprint = (R.parked p.val).footprint
    rw [hOut, D.Yfoot p]

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
  (D : UnaryParkingConnectors (P := P) R C hCount finish minWidth)




end FixedRunParking.UnaryParkingConnectors
end ContinuousRectangleTilings

end

/-! Extend the actual bilateral machine's parked connectors to the
selected collector cells. Keep every literal original source and every
already compiled unary collar on its original clock. -/

set_option autoImplicit false
set_option maxHeartbeats 11000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray
open StraightMovieBridge
open scoped Classical





private theorem univKey_bridgeUnion {α : Type} [Fintype α] {M : ℕ+} {movie : Fin 4}
    (Y : ↥(Finset.univ : Finset α) → StraightMovieBridge M movie) :
    (Finset.univ.biUnion fun p : α => (Y (univKey p)).cells) =
      Finset.univ.biUnion fun p : ↥(Finset.univ : Finset α) => (Y p).cells := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨p, hp⟩ => ⟨univKey p, hp⟩, fun ⟨p, hp⟩ => ⟨p.val, hp⟩⟩

private theorem reflect_incoming_movieCells {M : ℕ+} {movie : Fin 4}
    (Y : StraightMovieBridge M movie) :
    (Y.reflect 0).incoming.movieCells = reflectRegion movie 0 Y.outgoing.movieCells := by
  rw [PeriodicMovieClip.movieCells, PeriodicMovieClip.movieCells, reflectRegion_movie_extruded]
  rfl



theorem BilateralMachineUnaryParking.exists_uniform_collectorBridges_p2mProof_8bb868e2a226 {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) {M : ℕ+} {movie : Fin 4}
    (hM : ∀ V ∈ P, ∀ j, (V j : ℕ) ∣ (M : ℕ)) :
    ∃ transverse : ℕ, 0 < transverse ∧
    ∀ {κ : Type} {start : ℤ} {H middle collar center leftWidth rightWidth leftBound rightBound : ℕ}
    {FL FR : Finset (Site 4)} {A : HalfOpenLatticeBox 3} {J : Finset κ}
    {obstacle : κ → HalfOpenLatticeBox 3} {gap margin minWidth slotNeed : ℕ}
    {T : MachineRecodingTiming M start H middle collar center}
    {S : LiteralMoviePorts M movie (start + (H : ℤ)) leftWidth leftBound true FL}
    {R : LiteralMoviePorts M movie (start + ((H + middle : ℕ) : ℤ)) rightWidth rightBound false FR}
    (plan : BilateralMachineUnaryParking (P := P) T S R A J obstacle gap margin minWidth slotNeed)
    (C : LiteralMovieChronology T.left.upper T.right.lower M),
    C.count = 3 * (M : ℕ) → (∀ k < C.count, minWidth + (M : ℕ) ≤ (C.cell k).width) →
    (∀ p j, j ≠ (S.orientedParkingClip p).normal →
      (transverse : ℤ) ≤ (S.orientedParkingClip p).footprint.upper j - (S.orientedParkingClip p).footprint.lower j) →
    (∀ p j, j ≠ (R.orientedParkingClip p).normal →
      (transverse : ℤ) ≤ (R.orientedParkingClip p).footprint.upper j - (R.orientedParkingClip p).footprint.lower j) →
    ∃ F : MachineCollectorFace (P := P) (minWidth := minWidth) S C plan.left.parked,
    ∃ B : MachineCollectorFace (P := P) (minWidth := minWidth) R C plan.right.parked,
      (0 < S.count → ∃ D : LiteralMoviePorts.OrientedUnaryParkingPlan (P := P) S A J obstacle T.left
        T.left.upper gap margin minWidth slotNeed,
        D.parking = plan.left ∧ (∀ p, F.original p = D.steps.X (univKey p)) ∧
        ((Finset.univ.biUnion fun p => (F.bridge p).cells).filter fun u => u movie < T.left.upper) =
          ((Finset.univ.biUnion fun p => (D.steps.Y p).cells).filter fun u => u movie < T.left.upper)) ∧
      (0 < R.count → ∃ D : LiteralMoviePorts.OrientedUnaryParkingPlan (P := P) R A J obstacle
        (T.right.movieOriented false) (T.right.movieOriented false).upper gap margin minWidth slotNeed,
        D.parking = plan.right ∧ (∀ p, B.original p = (D.steps.X (univKey p)).reflect 0) ∧
        ((Finset.univ.biUnion fun p => (B.bridge p).cells).filter fun u => T.right.lower ≤ u movie) =
          ((reflectRegion movie 0 (Finset.univ.biUnion fun p => (D.steps.Y p).cells)).filter
            fun u => T.right.lower ≤ u movie)) := by
  obtain ⟨nF, hnF, buildF⟩ := FixedRunParking.UnaryParkingConnectors.exists_uniform_chargedForwardArrivals_at_literalCollectorPhaseSlots
    (movie := movie) hP hM
  obtain ⟨nB, _, buildB⟩ := FixedRunParking.UnaryParkingConnectors.exists_uniform_chargedBackwardArrivals_at_literalCollectorPhaseSlots
    (movie := movie) hP hM
  refine ⟨max nF nB, hnF.trans_le (le_max_left _ _), ?_⟩
  intro κ start H middle collar center lw rw lb rb FL FR A J obstacle gap margin minWidth slotNeed T S R plan C hCount hSlot hF hB
  have leftFace : ∃ F : MachineCollectorFace (P := P) (minWidth := minWidth) S C plan.left.parked,
      0 < S.count → ∃ D : LiteralMoviePorts.OrientedUnaryParkingPlan (P := P) S A J obstacle T.left
        T.left.upper gap margin minWidth slotNeed,
        D.parking = plan.left ∧ (∀ p, F.original p = D.steps.X (univKey p)) ∧
        ((Finset.univ.biUnion fun p => (F.bridge p).cells).filter fun u => u movie < T.left.upper) =
          ((Finset.univ.biUnion fun p => (D.steps.Y p).cells).filter fun u => u movie < T.left.upper) := by
    by_cases hPos : 0 < S.count
    · obtain ⟨D, hD⟩ := plan.leftPlan hPos
      obtain ⟨Y, hY, hRead⟩ := buildF D.steps C hCount le_rfl (Int.ModEq.refl _) hSlot
        (fun p _ j hj => (Int.ofNat_le.mpr (le_max_left nF nB)).trans (hF p j hj))
      have hSource (p : Fin S.count) : (S.orientedParkingClip p).movieCells = (S.box p).finsetCells := by
        simpa only [if_true] using S.unorientParkingClip_region p
      refine ⟨⟨fun p => D.steps.X (univKey p), fun p => Y (univKey p), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro p
        change (D.steps.X (univKey p)).outgoing.movieCells = _
        rw [D.steps.sourceExact (univKey p)]
        exact hSource p
      · intro p u hu
        exact (((D.steps.X (univKey p)).mem_cells_iff_interval u).mp hu).2.1.trans_le
          (D.steps.temporal_bounds (univKey p)).2.1
      · exact fun p => (hY (univKey p)).2.2.2.2.2.1
      · intro p
        change (Y (univKey p)).incoming.footprint = _
        rw [(hY (univKey p)).2.2.2.2.2.2.2.2.1, hD]
        rfl
      · intro p
        exact congrArg Prod.fst ((hY (univKey p)).2.2.2.2.2.1.trans
          (plan.left.collector_phase_preserved p (Finset.mem_univ _)).symm)
      · intro p
        exact ⟨(hY (univKey p)).2.1, (hY (univKey p)).2.2.1, (hY (univKey p)).2.2.2.2.1⟩
      · intro p
        change minWidth ≤ (Y (univKey p)).arrivalWidth ∧
          (Y (univKey p)).arrivalWidth < minWidth + (M : ℕ)
        rw [(hY (univKey p)).2.2.2.1]
        exact (D.steps.widths (univKey p)).2.2.2.2
      · exact fun p => D.steps.Xpositive (univKey p)
      · exact fun p => (hY (univKey p)).2.2.2.2.2.2.2.2.2.1
      · intro p
        rw [← hSource p]
        exact (hY (univKey p)).2.2.2.2.2.2.2.2.2.2
      · intro _
        exact ⟨D, hD, fun _ => rfl, by rwa [univKey_bridgeUnion Y]⟩
    · exact ⟨emptyMachineCollectorFace hPos, fun h => (hPos h).elim⟩
  have rightFace : ∃ B : MachineCollectorFace (P := P) (minWidth := minWidth) R C plan.right.parked,
      0 < R.count → ∃ D : LiteralMoviePorts.OrientedUnaryParkingPlan (P := P) R A J obstacle
        (T.right.movieOriented false) (T.right.movieOriented false).upper gap margin minWidth slotNeed,
        D.parking = plan.right ∧ (∀ p, B.original p = (D.steps.X (univKey p)).reflect 0) ∧
        ((Finset.univ.biUnion fun p => (B.bridge p).cells).filter fun u => T.right.lower ≤ u movie) =
          ((reflectRegion movie 0 (Finset.univ.biUnion fun p => (D.steps.Y p).cells)).filter
            fun u => T.right.lower ≤ u movie) := by
    by_cases hPos : 0 < R.count
    · obtain ⟨D, hD⟩ := plan.rightPlan hPos
      have hEnd : (T.right.movieOriented false).upper = 0 - T.right.lower := by
        change -T.right.lower = 0 - T.right.lower
        ring
      have hEndPhase : (T.right.movieOriented false).upper ≡ 0 - T.right.lower [ZMOD (M : ℤ)] :=
        hEnd ▸ Int.ModEq.refl _
      obtain ⟨Y, hY, hRead⟩ := buildB D.steps C 0 hCount hEnd.le hEndPhase hSlot
        (fun p _ j hj => (Int.ofNat_le.mpr (le_max_right nF nB)).trans (hB p j hj))
      have hSource (p : Fin R.count) : reflectRegion movie 0 (R.orientedParkingClip p).movieCells = (R.box p).finsetCells := by
        simpa only [Bool.false_eq_true, if_false] using R.unorientParkingClip_region p
      refine ⟨⟨fun p => (D.steps.X (univKey p)).reflect 0, fun p => Y (univKey p), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro p
        change ((D.steps.X (univKey p)).reflect 0).incoming.movieCells = _
        rw [reflect_incoming_movieCells, D.steps.sourceExact (univKey p)]
        exact hSource p
      · intro p u hu
        have ht := (((D.steps.X (univKey p)).reflect 0).mem_cells_iff_interval u |>.mp hu).1
        change 0 - ((D.steps.X (univKey p)).arrival + ((D.steps.X (univKey p)).arrivalWidth : ℤ)) ≤ u movie at ht
        have hBefore : (D.steps.X (univKey p)).arrival + ((D.steps.X (univKey p)).arrivalWidth : ℤ) ≤
            -T.right.lower := (D.steps.temporal_bounds (univKey p)).2.1
        change T.right.lower ≤ u movie
        omega
      · exact fun p => (hY (univKey p)).2.2.2.2.1
      · intro p
        change (Y (univKey p)).outgoing.footprint = _
        rw [(hY (univKey p)).2.2.2.2.2.2.2.1, hD]
        rfl
      · intro p
        exact congrArg Prod.fst ((hY (univKey p)).2.2.2.2.1.trans
          (plan.right.collector_phase_preserved p (Finset.mem_univ _)).symm)
      · intro p
        exact ⟨(hY (univKey p)).2.1, (hY (univKey p)).1, (hY (univKey p)).2.2.2.1⟩
      · intro p
        change minWidth ≤ (Y (univKey p)).outgoing.width ∧
          (Y (univKey p)).outgoing.width < minWidth + (M : ℕ)
        rw [(hY (univKey p)).2.2.1]
        exact (D.steps.widths (univKey p)).2.2.2.2
      · intro p
        rw [StraightMovieBridge.reflect_cells]
        exact (D.steps.Xpositive (univKey p)).reflect movie 0
      · exact fun p => (hY (univKey p)).2.2.2.2.2.2.2.2.1
      · intro p
        rw [← hSource p]
        exact (hY (univKey p)).2.2.2.2.2.2.2.2.2
      · intro _
        refine ⟨D, hD, fun _ => rfl, ?_⟩
        rw [univKey_bridgeUnion Y]
        simpa only [hEnd, sub_sub_cancel] using hRead
    · exact ⟨emptyMachineCollectorFace hPos, fun h => (hPos h).elim⟩
  obtain ⟨F, hReadF⟩ := leftFace
  obtain ⟨B, hReadB⟩ := rightFace
  exact ⟨F, B, hReadF, hReadB⟩

end ContinuousRectangleTilings.ProjectedArray

end

theorem solution : type_of% @ContinuousRectangleTilings.ProjectedArray.BilateralMachineUnaryParking.exists_uniform_collectorBridges_p2mProof_8bb868e2a226 := @ContinuousRectangleTilings.ProjectedArray.BilateralMachineUnaryParking.exists_uniform_collectorBridges_p2mProof_8bb868e2a226
