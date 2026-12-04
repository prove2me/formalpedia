-- Prove2me | solution 1 for ContinuousRectangleTilings.FixedRunParking.exists_unaryParkingConnectors
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:04:25.677148+00:00
-- url     : https://prove2.me/submissions/d99904d7-6b19-4c28-bec2-482aac0b5ab0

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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_28.hex_ad.Def_RectangleTilingsPeriodicStreamPair
import Definitions.hex_79.hex_b5.Def_RectangleTilingsRecodingFaceCharge
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_ed.hex_4d.Def_RectangleTilingsTwoAxisBands
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_91.hex_80.Def_RectangleTilingsTransverseStreamParking
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_fa.hex_a2.Def_RectangleTilingsUnaryParkingOrder
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering

/-! Place the complementary clips at the actual two faces of a periodic slab. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_complementary_stream_thickness (M : ℕ+) (before minimum : ℕ) :
    ∃ after : ℕ, minimum ≤ after ∧ after < minimum + (M : ℕ) ∧ (M : ℕ) ∣ before + after := by
  let total := roundUpMultiple (M : ℕ) ((before : ℤ) + (minimum : ℤ))
  obtain ⟨hd, hlo, hhi⟩ := roundUpMultiple_spec M.pos ((before : ℤ) + (minimum : ℤ))
  change (M : ℤ) ∣ total at hd
  change (before : ℤ) + (minimum : ℤ) ≤ total at hlo
  change total < (before : ℤ) + (minimum : ℤ) + (M : ℤ) at hhi
  let after := (total - (before : ℤ)).toNat
  have hAfter : (after : ℤ) = total - (before : ℤ) := Int.toNat_of_nonneg (by omega)
  refine ⟨after, ?_, ?_, ?_⟩
  · exact Int.ofNat_le.mp (by omega)
  · exact Int.ofNat_lt.mp (by push_cast; omega)
  · apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_add, hAfter, add_sub_cancel]
    exact hd



end ContinuousRectangleTilings

end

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

/-! Recode straight streams at literal movie faces without changing their normal supports. -/

set_option autoImplicit false
set_option maxHeartbeats 2250000
noncomputable section

namespace ContinuousRectangleTilings

theorem streamWidth_modEq_of_two_complements (M before middle after : ℕ)
    (h1 : M ∣ before + middle) (h2 : M ∣ middle + after) :
    Nat.ModEq M before after := by
  apply Int.natCast_modEq_iff.mp
  apply Int.modEq_iff_dvd.mpr
  have h := dvd_sub (Int.natCast_dvd_natCast.mpr h2) (Int.natCast_dvd_natCast.mpr h1)
  push_cast at h
  convert h using 1
  ring

/-- Both windows have widths fixed independently of the size or number
of the lanes and retain the original phase after the second join. -/
theorem exists_two_stream_complements (M : ℕ+) (before minimum : ℕ) :
    ∃ middle after : ℕ, minimum ≤ middle ∧ middle < minimum + (M : ℕ) ∧
      minimum ≤ after ∧ after < minimum + (M : ℕ) ∧
      (M : ℕ) ∣ before + middle ∧ (M : ℕ) ∣ middle + after ∧ Nat.ModEq (M : ℕ) before after := by
  obtain ⟨middle, hml, hmh, hm⟩ := exists_complementary_stream_thickness M before minimum
  obtain ⟨after, hal, hah, ha⟩ := exists_complementary_stream_thickness M middle minimum
  exact ⟨middle, after, hml, hmh, hal, hah, hm, ha, streamWidth_modEq_of_two_complements _ _ _ _ hm ha⟩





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

/-! The actual before and after bridges of one phase-recoding operation. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings.PeriodicMovieClip

variable {M : ℕ+} {movie : Fin 4}

/-- The outgoing raw width determines two complementary recoding clips
and an inward collector clip. All new widths can be chosen before the
actual slab lengths and positions are known. -/
theorem exists_recodeAndCollect_widths (S : PeriodicMovieClip M movie) (minimum : ℕ) :
    ∃ incoming outgoing collector : ℕ,
      minimum ≤ incoming ∧ incoming < minimum + (M : ℕ) ∧
      minimum ≤ outgoing ∧ outgoing < minimum + (M : ℕ) ∧
      minimum ≤ collector ∧ collector < minimum + (M : ℕ) ∧
      (M : ℕ) ∣ S.width + incoming ∧ (M : ℕ) ∣ incoming + outgoing ∧
      (M : ℕ) ∣ outgoing + collector ∧ Nat.ModEq (M : ℕ) S.width outgoing := by
  obtain ⟨incoming, outgoing, hil, hih, hol, hoh, hi, ho, phase⟩ :=
    exists_two_stream_complements M S.width minimum
  obtain ⟨collector, hcl, hch, hc⟩ := exists_complementary_stream_thickness M outgoing minimum
  exact ⟨incoming, outgoing, collector, hil, hih, hol, hoh, hcl, hch, hi, ho, hc, phase⟩

/-- Actual straight spans end precisely at the two faces exposed by the
recoding pair and by the final collector. The long normal interval of
the stream survives translation of the later span. -/
theorem exists_recodeAndCollect_bridges (S : PeriodicMovieClip M movie)
    (δ : Site 3) (hNormal : δ S.normal = 0)
    (lo : ℤ) (H : ℕ) (finish : ℤ) (incoming outgoing collector : ℕ)
    (hFirst : S.start + (S.width : ℤ) ≤ lo)
    (hFirstPhase : S.start + (S.width : ℤ) ≡ lo [ZMOD (M : ℤ)])
    (hLast : lo + (H : ℤ) ≤ finish)
    (hLastPhase : lo + (H : ℤ) ≡ finish [ZMOD (M : ℤ)])
    (hIn : (M : ℕ) ∣ S.width + incoming)
    (hOut : (M : ℕ) ∣ outgoing + collector) :
    ∃ first last : StraightMovieBridge M movie,
      first.outgoing = S ∧ first.incoming = S.atFace lo incoming ∧
      last.outgoing = (S.translateFootprint δ).atFace (lo + (H : ℤ) - (outgoing : ℤ)) outgoing ∧
      last.incoming = (S.translateFootprint δ).atFace finish collector ∧
      last.cut = lo + (H : ℤ) ∧
      last.incoming.axis = S.axis ∧ last.incoming.normalStart = S.normalStart ∧
      last.incoming.normalLength = S.normalLength := by
  let first : StraightMovieBridge M movie := ⟨S, lo, incoming, hFirst, hFirstPhase, hIn⟩
  let clip := (S.translateFootprint δ).atFace (lo + (H : ℤ) - (outgoing : ℤ)) outgoing
  have hCut : clip.start + (clip.width : ℤ) = lo + (H : ℤ) := by
    change lo + (H : ℤ) - (outgoing : ℤ) + (outgoing : ℤ) = _
    ring
  let last : StraightMovieBridge M movie :=
    ⟨clip, finish, collector, (le_of_eq hCut).trans hLast, hCut.symm ▸ hLastPhase, hOut⟩
  refine ⟨first, last, rfl, rfl, rfl, rfl, hCut, rfl, ?_, ?_⟩
  · exact S.translateFootprint_normalStart δ hNormal
  · exact S.translateFootprint_normalLength δ

end ContinuousRectangleTilings.PeriodicMovieClip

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











theorem parked_width (R : FixedRunParking M movie ambient I source J obstacle gap margin)
    (p : ι) (j : Fin 3) :
    (R.parked p).footprint.upper j - (R.parked p).footprint.lower j =
      (source p).footprint.upper j - (source p).footprint.lower j := by
  change R.shift p j + (source p).footprint.upper j - (R.shift p j + (source p).footprint.lower j) = _
  ring





end FixedRunParking
end ContinuousRectangleTilings

end

/-! Connect every original event port to its own unary parking slot
and then to its actual parked arrival. Each connection keeps its
original normal support and is positively tiled. -/

set_option autoImplicit false
set_option maxHeartbeats 6300000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking

open scoped Classical

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}



theorem exists_unaryParkingConnectors_p2mProof_fdd9c5101126 (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ transverse : ℕ, 0 < transverse ∧
    ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
      {ι κ : Type} {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
      {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
      (R : FixedRunParking M movie ambient I source J obstacle gap margin)
      (C : LiteralMovieChronology start finish M) (hCount : C.count = I.card)
      (arrival : ℤ) (minWidth : ℕ),
      (∀ p ∈ I, (source p).start + ((source p).width : ℤ) ≤ start ∧
        (source p).start + ((source p).width : ℤ) ≡ start [ZMOD (M : ℤ)]) →
      finish ≤ arrival → finish ≡ arrival [ZMOD (M : ℤ)] →
      (∀ k < C.count, 2 * (minWidth + (M : ℕ)) ≤ (C.cell k).width) →
      (∀ p ∈ I, ∀ j ≠ (source p).normal, (transverse : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j) →
      Nonempty (UnaryParkingConnectors (P := P) R C hCount arrival minWidth) := by
  classical
  obtain ⟨transverse, hPositive, bridgeFill⟩ := StraightMovieBridge.exists_uniform_positive hP movie
  refine ⟨transverse, hPositive, ?_⟩
  intro M hM ι κ ambient I source J obstacle gap margin start finish R C hCount arrival minWidth
    hStart hFinish hPhase hSizes hWidths
  choose before after finalWidth hBL hBU hAL hAU hFL hFU hFirst hPair hLast _ using
    fun p : ↥I => (source p.val).exists_recodeAndCollect_widths minWidth
  have hIndex (p : ↥I) : unaryOrder I p.val < C.count := hCount.symm ▸ unaryOrder_lt p.property
  have hCutPhase : finish ≡ start [ZMOD (M : ℤ)] := C.final ▸ C.phase C.count le_rfl
  have data (p : ↥I) :=
    let S := source p.val
    let W := C.cell (unaryOrder I p.val)
    let h := hIndex p
    have hUpper : W.lower + (W.width : ℤ) = W.upper := by
      have hw := W.width_cast
      omega
    have hEntry : W.lower ≡ start [ZMOD (M : ℤ)] := by
      rw [C.cell_lower h]
      exact C.phase _ h.le
    have hExit : W.upper ≡ start [ZMOD (M : ℤ)] := by
      rw [C.cell_upper h]
      exact C.phase _ (by omega)
    S.exists_recodeAndCollect_bridges (R.shift p.val) (R.normal_fixed p.val p.property) W.lower W.width
      arrival (before p) (after p) (finalWidth p)
      ((hStart p.val p.property).1.trans (C.cell_bounds h).1)
      ((hStart p.val p.property).2.trans hEntry.symm)
      (hUpper.symm ▸ (C.cell_bounds h).2.trans hFinish)
      (hUpper.symm ▸ hExit.trans (hCutPhase.symm.trans hPhase))
      (hFirst p) (hLast p)
  choose X Y hX hArrival hOut hParked hCut _ _ _ using data
  have hSlotWidth (p : ↥I) : before p + after p ≤ (C.cell (unaryOrder I p.val)).width := by
    have hb := hBU p
    have ha := hAU p
    have hc := hSizes _ (hIndex p)
    omega
  refine ⟨⟨before, after, finalWidth, (fun p => ⟨hBL p, hBU p, hAL p, hAU p, hFL p, hFU p⟩),
    hSlotWidth, hPair, X, Y, hX, hArrival, hOut, hParked,
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro p
    rw [hCut p]
    have h := (C.cell (unaryOrder I p.val)).width_cast
    omega
  · intro p
    change (X p).outgoing.start + ((X p).outgoing.width : ℤ) ≤ start
    rw [hX p]
    exact (hStart p.val p.property).1
  · intro p
    have h := congrArg PeriodicMovieClip.start (hParked p)
    change (Y p).arrival = arrival at h
    exact h.symm ▸ hFinish
  · intro p
    apply bridgeFill M hM (X p)
    rw [hX p]
    exact hWidths p.val p.property
  · intro p
    apply bridgeFill M hM (Y p)
    rw [hOut p]
    intro j hj
    change (transverse : ℤ) ≤ (R.parked p.val).footprint.upper j - (R.parked p.val).footprint.lower j
    rw [R.parked_width p.val j]
    exact hWidths p.val p.property j hj

end ContinuousRectangleTilings.FixedRunParking

end

theorem solution : type_of% @ContinuousRectangleTilings.FixedRunParking.exists_unaryParkingConnectors_p2mProof_fdd9c5101126 := @ContinuousRectangleTilings.FixedRunParking.exists_unaryParkingConnectors_p2mProof_fdd9c5101126
