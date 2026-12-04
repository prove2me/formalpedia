-- Prove2me | solution 1 for ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors.exists_uniform_chargedBackwardArrivals_at_literalCollectorPhaseSlots
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T11:50:48.994307+00:00
-- url     : https://prove2.me/submissions/f366abec-e636-4360-9278-e6c6136917bb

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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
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
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Definitions.hex_4b.hex_d6.Def_RectangleTilingsReflectedRegionCharge
import Definitions.hex_ed.hex_4d.Def_RectangleTilingsTwoAxisBands
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_91.hex_80.Def_RectangleTilingsTransverseStreamParking
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_54.hex_e8.Def_RectangleTilingsUnaryParkingChargeLedger
import Definitions.hex_1d.hex_e3.Def_RectangleTilingsUnaryParkedCollectorArrivals
import Definitions.hex_a8.hex_db.Def_RectangleTilingsBackwardUnaryParkingCharge
import Definitions.hex_fa.hex_a2.Def_RectangleTilingsUnaryParkingOrder
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_10.hex_14.Def_RectangleTilingsUnaryParkingAssembly
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_5f.hex_bd.Def_RectangleTilingsPhaseGroupedActiveSources
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_fc.hex_17.Def_RectangleTilingsTerminalStreamCharge
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap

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

/-! Reflection acts on the genuine rectangle charge quotient. The
linear part preserves the tile ideal because every reflected tile is
again an actual tile of the same palette. The affine part is its
literal translation monomial, rather than an identification of the
two unreflected charges. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical













theorem axisNegationChargeMap_monomial {d : ℕ} (axis : Fin d) (P : Finset (Box d))
    (u : Site d) :
    axisNegationChargeMap axis P (Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial u)) =
      Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial (axisNegation axis u)) := by
  unfold axisNegationChargeMap
  rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, axisNegationLaurent_monomial]



theorem reflectedChargeMap_finiteRegion {d : ℕ} (P : Finset (Box d)) (axis : Fin d)
    (center : ℤ) (U : Finset (Site d)) :
    reflectedChargeMap P axis center (finiteRegionCharge P U) =
      finiteRegionCharge P (reflectRegion axis center U) := by
  change _ * axisNegationChargeMap axis P (∑ u ∈ U, _) = _
  rw [map_sum, Finset.mul_sum]
  unfold finiteRegionCharge reflectRegion
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro u hu
  rw [axisNegationChargeMap_monomial, ← map_mul, ← latticeMonomial_add]
  congr 2
  funext j
  by_cases h : j = axis
  · subst j; simp [axisNegation, reflectSiteEquiv, reflectSite, sub_eq_add_neg]
  · simp [axisNegation, reflectSiteEquiv, reflectSite, h]

theorem finiteRegionCharge_reflect_sum_zero {d : ℕ} (P : Finset (Box d))
    (axis : Fin d) (center : ℤ) (U V : Finset (Site d))
    (h : finiteRegionCharge P U + finiteRegionCharge P V = 0) :
    finiteRegionCharge P (reflectRegion axis center U) +
      finiteRegionCharge P (reflectRegion axis center V) = 0 := by
  have hh := congrArg (reflectedChargeMap P axis center) h
  simpa only [map_add, map_zero, reflectedChargeMap_finiteRegion] using hh



end ContinuousRectangleTilings

end

/-! Backward arrivals retain their reflected original source charges,
their fixed actual widths, and the entire already constructed parking
reserve on the upper side of the collector. -/

set_option autoImplicit false
set_option maxHeartbeats 6200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

namespace StraightMovieBridge

theorem reflect_outgoing_movieCells {M : ℕ+} {movie : Fin 4}
    (X : StraightMovieBridge M movie) (center : ℤ) :
    (X.reflect center).outgoing.movieCells = reflectRegion movie center X.incoming.movieCells := by
  simp only [PeriodicMovieClip.movieCells]
  rw [reflectRegion_movie_extruded]
  rfl

end StraightMovieBridge



namespace FixedRunParking.UnaryParkingConnectors

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}

theorem exists_uniform_chargedBackwardArrivals_at_literalCollectorPhaseSlots_p2mProof_9da167cdc4da
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ transverse : ℕ, 0 < transverse ∧
    ∀ {ι κ : Type}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
  (D : UnaryParkingConnectors (P := P) R C hCount finish minWidth),
    ∀ {left right : ℤ} (K : LiteralMovieChronology left right M) (center : ℤ),
    K.count = 3 * (M : ℕ) → finish ≤ center - right → finish ≡ center - right [ZMOD (M : ℤ)] →
    (∀ k < K.count, minWidth + (M : ℕ) ≤ (K.cell k).width) →
    (∀ p ∈ I, ∀ j ≠ (source p).normal,
      (transverse : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j) →
    ∃ Y : ↥I → StraightMovieBridge M movie,
      (∀ p,
        let k := (collectorPhaseIndex M (Y p).outgoing.phaseGroup).val
        (Y p).cut = (K.cell k).upper ∧ right ≤ (Y p).arrival ∧
        (Y p).outgoing.width = D.finalWidth p ∧
        (Y p).outgoing.width ≤ (K.cell k).width ∧
        (Y p).outgoing.phaseGroup = (source p.val).phaseGroup ∧
        (Y p).outgoing.normalStart = (source p.val).normalStart ∧
        (Y p).outgoing.normalLength = (source p.val).normalLength ∧
        (Y p).outgoing.footprint = (R.parked p.val).footprint ∧
        FiniteRegionTiling P (Y p).cells ∧
        finiteRegionCharge P (reflectRegion movie center (source p.val).movieCells) +
          finiteRegionCharge P (Y p).outgoing.movieCells = 0) ∧
      ((Finset.univ.biUnion fun p => (Y p).cells).filter (fun u => center - finish ≤ u movie)) =
        (reflectRegion movie center (Finset.univ.biUnion fun p => (D.Y p).cells)).filter
          (fun u => center - finish ≤ u movie) := by
  obtain ⟨transverse, hT, place⟩ := exists_uniform_parkedCollectorArrivals (movie := movie) hP hM
  refine ⟨transverse, hT, ?_⟩
  intro ι κ ambient I source J obstacle gap margin start finish R C hCount minWidth D left right K center hK hRight hRightPhase hWidth hSource
  have place := place D
  let idx (r : CollectorPhaseGroup M) := (collectorPhaseIndex M r).val
  let atSlot (r : CollectorPhaseGroup M) := center - (K.cell (idx r)).upper
  have hIndex (r : CollectorPhaseGroup M) : idx r < K.count := hK.symm ▸ (collectorPhaseIndex M r).isLt
  have hTime (r : CollectorPhaseGroup M) : finish ≤ atSlot r := by
    have hUp := (K.cell_bounds (hIndex r)).2
    dsimp only [atSlot]
    omega
  have hFrom : right ≡ left [ZMOD (M : ℤ)] := K.final ▸ K.phase K.count le_rfl
  have hPhase (r : CollectorPhaseGroup M) : finish ≡ atSlot r [ZMOD (M : ℤ)] := by
    have hi := hIndex r
    have h := K.phase (idx r + 1) (by omega)
    rw [← K.cell_upper hi] at h
    exact hRightPhase.trans ((Int.ModEq.refl center).sub (hFrom.trans h.symm))
  obtain ⟨back, hBack, hRead⟩ := place atSlot hTime hPhase hSource
  let Y := fun p => (back p).reflect center
  refine ⟨Y, ?_, ?_⟩
  · intro p k
    obtain ⟨hOut, hW, hArrival, hg, hs, hn, hPositive, hCharge⟩ := hBack p
    have hNew : (Y p).outgoing.phaseGroup = (source p.val).phaseGroup := hg
    have hExactly : k = idx ((source p.val).phaseGroup) := congrArg idx hNew
    have hCut : (back p).cut ≤ finish := by
      have h := (D.afterCut p).trans_le ((C.cell_bounds (index (C := C) (hCount := hCount) p).isLt).2)
      simpa only [StraightMovieBridge.cut, hOut] using h
    have hStart : (Y p).cut = center - (back p).arrival := by
      change center - ((back p).arrival + ((back p).arrivalWidth : ℤ)) + ((back p).arrivalWidth : ℤ) = _
      ring
    have hEnd : right ≤ (Y p).arrival := by
      change right ≤ center - (back p).cut
      omega
    refine ⟨?_, hEnd, hW, ?_, hNew, hs, hn, ?_, ?_, ?_⟩
    · rw [hStart, hArrival, hExactly]
      dsimp only [atSlot]
      ring
    · change (back p).arrivalWidth ≤ (K.cell k).width
      rw [hW, hExactly]
      exact (D.widths p).2.2.2.2.2.le.trans (hWidth _ (hIndex _))
    · change (back p).outgoing.footprint = (R.parked p.val).footprint
      rw [hOut, D.Yfoot p]
    · change FiniteRegionTiling P ((back p).reflect center).cells
      rw [StraightMovieBridge.reflect_cells]
      exact hPositive.reflect movie center
    · rw [show (Y p).outgoing.movieCells = reflectRegion movie center (back p).incoming.movieCells
        from (back p).reflect_outgoing_movieCells center]
      exact finiteRegionCharge_reflect_sum_zero P movie center _ _ hCharge
  · have hUnion : (Finset.univ.biUnion fun p => (Y p).cells) =
        reflectRegion movie center (Finset.univ.biUnion fun p => (back p).cells) := by
      ext u
      simp only [Finset.mem_biUnion, mem_reflectRegion, Y, StraightMovieBridge.reflect_cells]
    rw [hUnion, reflectRegion_filter_before, reflectRegion_filter_before, hRead]

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
  (D : UnaryParkingConnectors (P := P) R C hCount finish minWidth)




end FixedRunParking.UnaryParkingConnectors
end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors.exists_uniform_chargedBackwardArrivals_at_literalCollectorPhaseSlots_p2mProof_9da167cdc4da := @ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors.exists_uniform_chargedBackwardArrivals_at_literalCollectorPhaseSlots_p2mProof_9da167cdc4da
