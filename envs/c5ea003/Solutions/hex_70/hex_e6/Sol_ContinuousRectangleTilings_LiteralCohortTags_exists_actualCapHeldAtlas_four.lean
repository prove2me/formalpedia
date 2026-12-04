-- Prove2me | solution 1 for ContinuousRectangleTilings.LiteralCohortTags.exists_actualCapHeldAtlas_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:24:24.252649+00:00
-- url     : https://prove2.me/submissions/df43eca2-91bf-4c2f-b8f1-2241242d201f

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_4f.hex_4a.Def_RectangleTilingsAttachedCapRoomReservations
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_44.hex_de.Def_RectangleTilingsPhysicalArrayUpdates
import Definitions.hex_b4.hex_7b.Def_RectangleTilingsLiteralArrayTracks
import Definitions.hex_9e.hex_be.Def_RectangleTilingsPositiveMovieSlices
import Definitions.hex_33.hex_3e.Def_RectangleTilingsOrdinaryHeldStationaryRegistry
import Definitions.hex_da.hex_21.Def_RectangleTilingsRestrictedHeldRoomAtlas
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_e8.hex_a0.Def_RectangleTilingsArrayGridPlacement
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Theorems.hex_dc.hex_db.Thm_ContinuousRectangleTilings_LiteralCohortTags_exists_positiveCoarseHeldRoomAtlas_three

/-! The next event's actual residue rooms have separate periodic envelopes
inside the shared machine, with a known count before any cap is compiled. -/

set_option autoImplicit false
set_option maxHeartbeats 7500000

namespace ContinuousRectangleTilings.ProjectedArray.SharedMovieEndpointGrid

variable {κ : Type} {M : ℕ+} {events : ℕ}
  {base : HalfOpenLatticeBox 3} {J : Finset κ} {obs : κ → HalfOpenLatticeBox 3}
  {side width depth margin outerMargin guard : ℕ}
  (G : SharedMovieEndpointGrid M events base J obs side width depth margin outerMargin guard)



theorem room_inner_margin (tag : MovieEndpointTag M events) (j : Fin 3) :
    G.machine.lower j + (margin : ℤ) ≤ (G.room tag).lower j ∧
      (G.room tag).upper j + (margin : ℤ) ≤ G.machine.upper j := by
  by_cases hj : j = 0
  · subst j
    have h := G.strips tag 0 (arrayGridStrip G.machine 1 width (movieEndpointColumn tag).val) (Or.inr rfl)
    simpa only [arrayGridStrip, HalfOpenLatticeBox.axisSlab, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1)] using h
  · have h := G.strips tag j (arrayGridStrip G.machine 0 width (movieEndpointRow tag).val) (Or.inl rfl)
    simpa only [arrayGridStrip, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using h







end ContinuousRectangleTilings.ProjectedArray.SharedMovieEndpointGrid

/-! The independent cap and other held rooms may span several coarse mesh cells. -/
set_option autoImplicit false
set_option maxHeartbeats 4400000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray

/-- The chosen cap does not move. Round its enclosing box out to the
ordinary grid, with explicit room for its existing boundary. -/
theorem exists_zeroPhaseCoarseHeldEnclosure (mesh : ℕ+) (extra : ℕ)
    (R B : HalfOpenLatticeBox 3)
    (hR : ∀ j, R.lower j ≤ R.upper j)
    (hInside : ∀ j, B.lower j + (extra : ℤ) + (mesh : ℤ) ≤ R.lower j ∧
      R.upper j + (extra : ℤ) + (mesh : ℤ) ≤ B.upper j) :
    ∃ C : HalfOpenLatticeBox 3, R.IsNestedIn C ∧ C.IsNestedIn B ∧
      (∀ j, (mesh : ℤ) ∣ C.lower j ∧ (mesh : ℤ) ∣ C.upper j) ∧
      (∀ j, (extra : ℤ) ≤ R.lower j - C.lower j ∧ (extra : ℤ) ≤ C.upper j - R.upper j) ∧
      (∀ j, R.lower j - C.lower j < (extra : ℤ) + (mesh : ℤ) ∧
        C.upper j - R.upper j < (extra : ℤ) + (mesh : ℤ)) := by
  let C : HalfOpenLatticeBox 3 :=
    ⟨fun j => -roundUpMultiple (mesh : ℕ) (-R.lower j + (extra : ℤ)),
      fun j => roundUpMultiple (mesh : ℕ) (R.upper j + (extra : ℤ))⟩
  have hExtra (j : Fin 3) : (extra : ℤ) ≤ R.lower j - C.lower j ∧
      (extra : ℤ) ≤ C.upper j - R.upper j := by
    have hl := (roundUpMultiple_spec mesh.pos (-R.lower j + (extra : ℤ))).2.1
    have hu := (roundUpMultiple_spec mesh.pos (R.upper j + (extra : ℤ))).2.1
    change (extra : ℤ) ≤ R.lower j - -roundUpMultiple (mesh : ℕ) (-R.lower j + (extra : ℤ)) ∧
      (extra : ℤ) ≤ roundUpMultiple (mesh : ℕ) (R.upper j + (extra : ℤ)) - R.upper j
    exact ⟨by omega, by omega⟩
  have hBeyond (j : Fin 3) : R.lower j - C.lower j < (extra : ℤ) + (mesh : ℤ) ∧
      C.upper j - R.upper j < (extra : ℤ) + (mesh : ℤ) := by
    have hl := (roundUpMultiple_spec mesh.pos (-R.lower j + (extra : ℤ))).2.2
    have hu := (roundUpMultiple_spec mesh.pos (R.upper j + (extra : ℤ))).2.2
    change R.lower j - -roundUpMultiple (mesh : ℕ) (-R.lower j + (extra : ℤ)) < (extra : ℤ) + (mesh : ℤ) ∧
      roundUpMultiple (mesh : ℕ) (R.upper j + (extra : ℤ)) - R.upper j < (extra : ℤ) + (mesh : ℤ)
    exact ⟨by omega, by omega⟩
  have hNested (j : Fin 3) : C.lower j ≤ R.lower j ∧ R.lower j ≤ R.upper j ∧ R.upper j ≤ C.upper j := by
    have h := hExtra j
    have hn := Int.natCast_nonneg extra
    exact ⟨by omega, hR j, by omega⟩
  refine ⟨C, hNested, ?_, ?_, hExtra, hBeyond⟩
  · intro j
    have h := hNested j
    have hw := hBeyond j
    have hi := hInside j
    exact ⟨by omega, by omega, by omega⟩
  · intro j
    exact ⟨dvd_neg.mpr (roundUpMultiple_spec mesh.pos _).1, (roundUpMultiple_spec mesh.pos _).1⟩



end ContinuousRectangleTilings.LiteralCohortTags

end

/-! Each actual cap array has a bounded positive grid enclosure. The cap
outlets can pass through their shared compartment while clearing every
array enclosure used by the attached ordinary birth. -/

set_option autoImplicit false
set_option maxHeartbeats 7000000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray
open scoped Classical

theorem exists_actualCapHeldAtlas_four_p2mProof_01ddcb9d2eac {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ scale ≥ minimum,
    ∃ capGap depth : ℕ,
    ∀ {ι : Type} {B : HalfOpenLatticeBox 3} {events : ℕ}
      {I : Finset ι} {obs : ι → HalfOpenLatticeBox 3} {side width depth' margin outerMargin guard : ℕ}
      (G : SharedMovieEndpointGrid M events B I obs side width depth' margin outerMargin guard)
      (tag : MovieEndpointTag M events) (U : ArrayBoundary P movie scale) (mesh : ℕ+) (fat : ℕ),
    let extra := max capGap (mesh : ℕ)
    let grow := extra + (mesh : ℕ)
    let short := scale * (M : ℕ) + 2 * grow
    let actual (p : ↥U.carriers) := (arrayFootprint movie (U.atom p.val) scale).finsetCells
    (M : ℕ) ∣ (mesh : ℕ) → fat ≤ (mesh : ℕ) → depth ≤ (mesh : ℕ) → grow ≤ margin → max fat 1 ≤ outerMargin →
    (∀ p ∈ U.carriers, (arrayFootprint movie (U.atom p) scale).IsNestedIn (G.room tag)) →
    ((U.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (U.atom p) scale).SeparatedBy (arrayFootprint movie (U.atom q) scale)
        ((2 * grow + 1 : ℕ) : ℤ)) →
    ∃ T : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B 0 mesh fat (short + 2) actual (fun _ => 0),
      Finset.univ.biUnion actual = U.footprintSupport ∧
      (∀ p, (T.box p).IsNestedIn G.machine) ∧
      (∀ p t, t ≠ tag → ∀ δ : ℕ, δ + grow ≤ margin → (G.room t).SeparatedBy (T.box p) (δ : ℤ)) ∧
      (∀ p (R : HalfOpenLatticeBox 3) (δ : ℕ),
        R.SeparatedBy (arrayFootprint movie (U.atom p.val) scale) ((δ + grow : ℕ) : ℤ) →
        R.SeparatedBy (T.box p) (δ : ℤ)) := by
  obtain ⟨threshold, hThreshold, plan⟩ := exists_positiveCoarseHeldRoomAtlas_three hP movie
  refine ⟨threshold, hThreshold, ?_⟩
  intro M hM hTM
  obtain ⟨minimum, hMinimum, plan⟩ := plan M hM hTM
  refine ⟨minimum, hMinimum, ?_⟩
  intro scale hScale
  obtain ⟨capGap, depth, compile⟩ := plan scale hScale 1
  refine ⟨capGap, depth, ?_⟩
  intro ι B events I obs side width depth' margin outerMargin guard G tag U mesh fat extra grow short actual
    hMeshM hFat hDepth hMargin hOuter hHeld hPair
  let box (p : ↥U.carriers) := arrayFootprint movie (U.atom p.val) scale
  have roomAt (p : ↥U.carriers) := exists_zeroPhaseCoarseHeldEnclosure mesh extra (box p) G.machine
    (fun j => (hHeld p.val p.property j).2.1) (fun j => by
      have hg := G.room_inner_margin tag j
      have hh := hHeld p.val p.property j
      have hm : (extra : ℤ) + (mesh : ℤ) ≤ margin := by exact_mod_cast hMargin
      dsimp only [box]
      exact ⟨by omega, by omega⟩)
  choose room hBox hMachine hGrid hClear hGrow using roomAt
  let single (p : ↥U.carriers) := U.restrictKeys {p.val}
  have hLocal (p : ↥U.carriers) : (single p).carriers = {p.val} :=
    Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr p.property)
  have hLocalMask (p : ↥U.carriers) : (single p).footprintSupport = actual p := by
    unfold ArrayBoundary.footprintSupport
    rw [hLocal, Finset.singleton_biUnion]
    rfl
  have hGrowInt : (grow : ℤ) = (extra : ℤ) + (mesh : ℤ) := by simp [grow]
  have hBoxGrow (p : ↥U.carriers) (j : Fin 3) :
      (box p).lower j - (room p).lower j ≤ (grow : ℤ) ∧
      (room p).upper j - (box p).upper j ≤ (grow : ℤ) := by
    rw [hGrowInt]
    exact ⟨(hGrow p j).1.le, (hGrow p j).2.le⟩
  have hApart : Pairwise fun p q => (room p).SeparatedBy (room q) 1 := by
    intro p q hn
    have hp := hPair p.property q.property (fun he => hn (Subtype.ext he))
    apply HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions (budgetB := (grow : ℤ)) (budgetC := (grow : ℤ))
      (B := box p) (C := box q) _ (hBoxGrow p) (hBoxGrow q)
    exact hp.lower_gap (by push_cast; omega)
  have hWidthBox (p : ↥U.carriers) (j : Fin 3) : (box p).upper j - (box p).lower j ≤ (scale * (M : ℕ) : ℕ) := by
    change (arrayFootprint movie (U.atom p.val) scale).upper j - (arrayFootprint movie (U.atom p.val) scale).lower j ≤ _
    rw [arrayFootprint_width]
    exact Int.ofNat_le.mpr (Nat.mul_le_mul_left _ (Nat.le_of_dvd M.pos
      (hM _ (U.atom p.val).tile.property (movie.succAbove j))))
  have hWidth (p : ↥U.carriers) (j : Fin 3) :
      (mesh : ℤ) ≤ (room p).upper j - (room p).lower j ∧
      (room p).upper j - (room p).lower j ≤ (short : ℤ) := by
    have h := hClear p j
    have hInner := (hBox p j).2.1
    have hex : (mesh : ℤ) ≤ (extra : ℤ) := Int.ofNat_le.mpr (le_max_right _ _)
    have hWidth := hWidthBox p j
    have hBounds := hBoxGrow p j
    change (mesh : ℤ) ≤ _ ∧ (room p).upper j - (room p).lower j ≤ (((scale * (M : ℕ)) + 2 * grow : ℕ) : ℤ)
    push_cast
    omega
  obtain ⟨T, hT⟩ := compile B 0 mesh fat extra short room single (fun _ => 0)
    mesh.pos hFat hMeshM (le_max_left _ _) hDepth (fun p => by rw [hLocal]; simp)
    (fun p q hq j => by
      have heq : q = p.val := Finset.mem_singleton.mp (hLocal p ▸ hq)
      subst q
      exact ⟨by have h := (hClear p j).1; change _ ≤ (box p).lower j; omega,
        by have h := (hClear p j).2; change (box p).upper j + _ ≤ _; omega⟩)
    (fun p q hq r hr hn => (hn ((Finset.mem_singleton.mp (hLocal p ▸ hq)).trans (Finset.mem_singleton.mp (hLocal p ▸ hr)).symm)).elim)
    hWidth (fun p j => ⟨Int.modEq_zero_iff_dvd.mpr (hGrid p j).1, Int.modEq_zero_iff_dvd.mpr (hGrid p j).2⟩)
    (fun p j => by
      have h := hMachine p j
      have hb := G.wall j
      have ho := Int.ofNat_le.mpr hOuter
      exact ⟨by omega, by omega⟩) hApart
  let T' : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B 0 mesh fat (short + 2) actual (fun _ => 0) :=
    { T with
      contains := fun p => hLocalMask p ▸ T.contains p
      tiling := fun p => hLocalMask p ▸ T.tiling p }
  have hEq : T'.box = room := hT
  have hApply (p : ↥U.carriers) (R : HalfOpenLatticeBox 3) (δ : ℕ)
      (h : R.SeparatedBy (box p) ((δ + grow : ℕ) : ℤ)) : R.SeparatedBy (T'.box p) (δ : ℤ) := by
    rw [hEq]
    exact HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions (budgetB := 0) (budgetC := (grow : ℤ))
      (by push_cast at h; simpa only [zero_add] using h) (fun _ => by simp) (hBoxGrow p)
  refine ⟨T', ?_, fun p => by rw [hEq]; exact hMachine p, ?_, hApply⟩
  · ext x
    simp only [ArrayBoundary.footprintSupport, Finset.mem_biUnion, Finset.mem_univ, true_and, actual]
    exact ⟨fun ⟨p, hp⟩ => ⟨p.val, p.property, hp⟩, fun ⟨p, hp, hx⟩ => ⟨⟨p, hp⟩, hx⟩⟩
  · intro p t ht δ hδ
    exact hApply p (G.room t) δ ((((G.roomPair ht).symm.subbox_left (hHeld p.val p.property)).symm).lower_gap (Int.ofNat_le.mpr hδ))

end ContinuousRectangleTilings.LiteralCohortTags

end

theorem solution : type_of% @ContinuousRectangleTilings.LiteralCohortTags.exists_actualCapHeldAtlas_four_p2mProof_01ddcb9d2eac := @ContinuousRectangleTilings.LiteralCohortTags.exists_actualCapHeldAtlas_four_p2mProof_01ddcb9d2eac
