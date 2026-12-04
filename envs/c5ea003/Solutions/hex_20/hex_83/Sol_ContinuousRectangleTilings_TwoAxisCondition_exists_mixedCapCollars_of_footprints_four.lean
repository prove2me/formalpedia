-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_mixedCapCollars_of_footprints_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:06:59.283126+00:00
-- url     : https://prove2.me/submissions/e082589c-6aad-475a-a101-9283dcde48c2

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
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_79.hex_af.Def_RectangleTilingsMixedCapCollars
import Definitions.hex_ab.hex_ca.Def_RectangleTilingsScheduledCapInputs
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Theorems.hex_61.hex_4b.Thm_ContinuousRectangleTilings_exists_scheduledCapInputFootprints_of_geometry_four
import Theorems.hex_2a.hex_95.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_mixedCapCollars_four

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

theorem DirectionalHoleKind.base_gap_of_not_run {movie : Fin 4} (kind : DirectionalHoleKind movie)
    (hKind : kind.isBaseRun = false) (g₀ G : ℕ) (j : Fin 3) :
    kind.requiredGap g₀ G (movie.succAbove j) = G := by
  rw [DirectionalHoleKind.requiredGap.eq_def, if_neg (Fin.succAbove_ne _ _)]
  cases kind <;> first | rfl | cases hKind



end ContinuousRectangleTilings

end

/-! Build mixed cap collars directly from the scheduled physical holes. -/

set_option autoImplicit false
set_option maxHeartbeats 5100000

noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_mixedCapCollars_of_footprints_four_p2mProof_967db2bde6a2 {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (radius : ℤ) (hRadius : 0 ≤ radius) (pad : ℕ) :
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ {ι β : Type} (I : Finset ι) (A : HalfOpenLatticeBox 4) (B : ι → HalfOpenLatticeBox 4)
      (kind : ι → DirectionalHoleKind movie) (assign : PhysicalRunIndex I kind → β)
      (band : β → EventInterval) (g0 B0 G bottom top expansion : ℕ)
      (pack : ∀ p : PhysicalRunIndex I kind,
        ScheduledRunFootprint A (B p.val) movie (physicalRunAxis p).val M bottom top expansion (band (assign p))),
    minimum ≤ g0 →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
    finiteRegionCharge P (A.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) = 0 →
    ∀ (upper : Bool) (height W coarse : ℕ) (space : ℤ) (z : ℤ),
    minimum ≤ height → height < g0 → max minimum (max pad coarse) ≤ W → (M : ℕ) ∣ W → 0 ≤ space →
    space + 2 * radius + (M : ℤ) < (W : ℤ) →
    A.lower movie ≤ z ∧ z < A.upper movie →
    (if upper then A.upper movie - (height : ℤ) ≤ z ∧ z < A.upper movie
      else A.lower movie ≤ z ∧ z < A.lower movie + (height : ℤ)) →
    (6 * coarse + 1) + 2 * (W + 4 * coarse) + 2 * expansion ≤ G →
    W + 4 * coarse + expansion ≤ G →
    W + max (4 * coarse) pad ≤ G →
    (∀ j ≠ movie, ((max B0 expansion + 2 * (W + 4 * coarse) + 1 : ℕ) : ℤ) ≤ A.upper j - A.lower j) →
    let start := if upper then A.upper movie - (height : ℤ) else A.lower movie
    let J := physicalCapInventory I A B movie upper
    let regular := J.filter (fun p => (kind p).isBaseRun = false)
    let runs := J.filter (fun p => (kind p).isBaseRun = true)
    let base := projectedLatticeBox A movie
    ∃ Q : ι → HalfOpenLatticeBox 3,
      (∀ p ∈ regular, Q p = projectedLatticeBox (B p) movie) ∧
      (∀ p (hp : p ∈ runs), let hi := Finset.mem_filter.mp hp
        let r : PhysicalRunIndex I kind := ⟨p, ((mem_physicalCapInventory I A B movie upper p).mp hi.1).1, hi.2⟩
        Q p = projectedLatticeBox (pack r).reserve movie) ∧
      (regular.disjSum runs).card ≤ I.card ∧
      finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie)
        (base.finsetCells \ (regular.disjSum runs).biUnion (fun p => ((Sum.elim Q Q) p).finsetCells)) = 0 ∧
      ∃ C : MixedCapCollars P M movie base (regular.disjSum runs) (Sum.elim Q Q)
        start height pad coarse radius space,
        (∀ p ∈ regular.disjSum runs, ∀ j,
          (projectedLatticeBox (B ((Sum.elim id id) p)) movie).lower j - (C.outer p).lower j ≤
            ((W + 4 * coarse + expansion : ℕ) : ℤ) ∧
          (C.outer p).upper j - (projectedLatticeBox (B ((Sum.elim id id) p)) movie).upper j ≤
            ((W + 4 * coarse + expansion : ℕ) : ℤ)) ∧
        ∀ p (hp : p ∈ runs), (C.collars ⟨.inr p, Finset.inr_mem_disjSum.mpr hp⟩).count = 0 := by
  classical
  obtain ⟨minimum, hMin, build⟩ := hP.exists_mixedCapCollars_four M hM movie radius hRadius pad
  refine ⟨minimum, hMin, ?_⟩
  intro ι β I A B kind assign band g0 B0 G bottom top expansion pack hG0 hAdmiss hSep hZero
    upper height W coarse space z hMinH hHt hW hPeriod hSpace hWide hInside hz hSepG hShortG hBoundG
    hRoom start J regular runs base
  let sep := (6 * coarse + 1) + 2 * (W + 4 * coarse)
  obtain ⟨Q, normal, hQ, hQMin, hQSep, hQZero, hRegular, hRun⟩ :=
    exists_scheduledCapInputFootprints_of_geometry_four hP M hM I A B movie kind assign band g0 B0 G bottom top
      expansion sep (W + 4 * coarse) pack hAdmiss hSep hZero hSepG hShortG upper height hHt z hInside hz
  have hInfo (p : ι) (hp : p ∈ J) := (mem_physicalCapInventory I A B movie upper p).mp hp
  let field : ι ⊕ ι → ι := Sum.elim id id
  have hJ (p : ι ⊕ ι) (hp : p ∈ regular.disjSum runs) : field p ∈ J := by
    cases p with
    | inl p => exact (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hp)).1
    | inr p => exact (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hp)).1
  have hSame {p q : ι ⊕ ι} (hp : p ∈ regular.disjSum runs) (hq : q ∈ regular.disjSum runs)
      (h : field p = field q) : p = q := by
    cases p with
    | inl p =>
      cases q with
      | inl q => exact congrArg Sum.inl h
      | inr q =>
        change p = q at h
        subst q
        have h₁ := (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hp)).2
        have h₂ := (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hq)).2
        rw [h₁] at h₂
        contradiction
    | inr p =>
      cases q with
      | inl q =>
        change p = q at h
        subst q
        have h₁ := (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hp)).2
        have h₂ := (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hq)).2
        rw [h₂] at h₁
        contradiction
      | inr q => exact congrArg Sum.inr h
  have hI (p : ι) (hp : p ∈ J) : p ∈ I := (hInfo p hp).1
  let embed (p : ↥(regular.disjSum runs)) : ↥J := ⟨field p.val, hJ p.val p.property⟩
  have hEmbed : Function.Injective embed := fun x y h =>
    Subtype.ext (hSame x.property y.property (congrArg (fun t : ↥J => t.val) h))
  have hCount : (regular.disjSum runs).card ≤ I.card :=
    (show (regular.disjSum runs).card ≤ J.card from
      by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective embed hEmbed).trans
      (Finset.card_le_card hI)
  have hUn : (regular.disjSum runs).biUnion (fun p => ((Sum.elim Q Q) p).finsetCells) =
      J.biUnion (fun p => (Q p).finsetCells) := by
    ext u
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨p, hp, hu⟩
      have h : ((Sum.elim Q Q) p) = Q (field p) := by cases p <;> rfl
      exact ⟨field p, hJ p hp, h ▸ hu⟩
    · rintro ⟨p, hp, hu⟩
      cases hk : (kind p).isBaseRun
      · exact ⟨.inl p, Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨hp, hk⟩), hu⟩
      · exact ⟨.inr p, Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨hp, hk⟩), hu⟩
  have hG0' : (minimum : ℤ) ≤ g0 := Int.ofNat_le.mpr hG0
  have hS (p q : ι ⊕ ι) (hp : p ∈ regular.disjSum runs) (hq : q ∈ regular.disjSum runs) (hn : p ≠ q) :
      ((Sum.elim Q Q) p).SeparatedBy ((Sum.elim Q Q) q) (sep : ℤ) := by
    have h (r : ι ⊕ ι) : ((Sum.elim Q Q) r) = Q (field r) := by cases r <;> rfl
    rw [h p, h q]
    exact hQSep (hJ p hp) (hJ q hq) (fun h => hn (hSame hp hq h))
  have hRegularWidth (p : ι) (hp : p ∈ regular) (j : Fin 3) :
      (minimum : ℤ) ≤ (Q p).upper j - (Q p).lower j ∧
        (Q p).upper j - (Q p).lower j ≤ ((max B0 expansion : ℕ) : ℤ) := by
    obtain ⟨hj, hn⟩ := Finset.mem_filter.mp hp
    refine ⟨hG0'.trans (hQMin p hj j), ?_⟩
    rw [hRegular p hj hn]
    exact ((hAdmiss p (hI p hj)).projected_width_bound hn j).trans (Int.ofNat_le.mpr (le_max_left _ _))
  have hRegularWall (p : ι) (hp : p ∈ regular) (j : Fin 3) :
      ((Q p).lower j = base.lower j ∨ ((W + max (4 * coarse) pad : ℕ) : ℤ) ≤ (Q p).lower j - base.lower j) ∧
      ((Q p).upper j = base.upper j ∨ ((W + max (4 * coarse) pad : ℕ) : ℤ) ≤ base.upper j - (Q p).upper j) := by
    obtain ⟨hj, hn⟩ := Finset.mem_filter.mp hp
    have h := (hAdmiss p (hI p hj)).boundary_gaps (movie.succAbove j)
    rw [(kind p).base_gap_of_not_run hn g0 G j] at h
    rw [hRegular p hj hn]
    exact ⟨h.1.imp_right ((Int.ofNat_le.mpr hBoundG).trans), h.2.imp_right ((Int.ofNat_le.mpr hBoundG).trans)⟩
  have hRunE (p : ι) (hp : p ∈ runs) := hRun p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
  have hRunWall (p : ι) (hp : p ∈ runs) (j : Fin 3) :
      let need : ℤ := ((if j = normal p then minimum else W + 4 * coarse : ℕ) : ℤ)
      ((Q p).lower j = base.lower j ∨ need ≤ (Q p).lower j - base.lower j) ∧
      ((Q p).upper j = base.upper j ∨ need ≤ base.upper j - (Q p).upper j) := by
    have h := (hRunE p hp).2.2.2.2 j
    by_cases hj : j = normal p
    · simp only [hj, if_true] at h ⊢
      exact ⟨h.1.imp_right hG0'.trans, h.2.imp_right hG0'.trans⟩
    · simpa only [hj, if_false] using h
  obtain ⟨C, hCollars, hBlank⟩ := build regular runs base Q Q normal start height W coarse (max B0 expansion) space
    hMinH hW hPeriod hSpace hWide (fun j => hRoom (movie.succAbove j) (Fin.succAbove_ne _ _))
    (fun p hp => hQ p (Finset.mem_filter.mp hp).1) hRegularWidth hRegularWall
    (fun p hp => hQ p (Finset.mem_filter.mp hp).1)
    (fun p hp j => hG0'.trans (hQMin p (Finset.mem_filter.mp hp).1 j))
    (fun p hp j hn => ((hRunE p hp).2.2.2.1 j hn).trans (Int.ofNat_le.mpr (le_max_right _ _)))
    (fun p hp => (hRunE p hp).2.2.1) hRunWall (fun _ hp _ hq hn => hS _ _ hp hq hn)
  refine ⟨Q, fun p hp => hRegular p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2,
    (fun p hp => (hRunE p hp).1), hCount, by rw [hUn]; exact hQZero, C, ?_, hBlank⟩
  intro p hp j
  have hc := hCollars p hp j
  cases p with
  | inl p =>
      have hr := hRegular p (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hp)).1
        (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hp)).2
      change (Q p).lower j - (C.outer (.inl p)).lower j ≤ _ ∧
        (C.outer (.inl p)).upper j - (Q p).upper j ≤ _ at hc
      rw [hr] at hc
      change (projectedLatticeBox (B p) movie).lower j - (C.outer (.inl p)).lower j ≤ _ ∧
        (C.outer (.inl p)).upper j - (projectedLatticeBox (B p) movie).upper j ≤ _
      push_cast at hc ⊢
      exact ⟨by omega, by omega⟩
  | inr p =>
      have hp' := Finset.inr_mem_disjSum.mp hp
      have hr := hRunE p hp'
      let hi := Finset.mem_filter.mp hp'
      let run : PhysicalRunIndex I kind :=
        ⟨p, ((mem_physicalCapInventory I A B movie upper p).mp hi.1).1, hi.2⟩
      have hQp : Q p = projectedLatticeBox (pack run).reserve movie := hr.1
      have hg := (pack run).geometry.transverse_expansion (movie.succAbove j) (Fin.succAbove_ne _ _)
      change (Q p).lower j - (C.outer (.inr p)).lower j ≤ _ ∧
        (C.outer (.inr p)).upper j - (Q p).upper j ≤ _ at hc
      rw [hQp] at hc
      change (projectedLatticeBox (B p) movie).lower j - (C.outer (.inr p)).lower j ≤ _ ∧
        (C.outer (.inr p)).upper j - (projectedLatticeBox (B p) movie).upper j ≤ _
      change (projectedLatticeBox (B p) movie).lower j - (projectedLatticeBox (pack run).reserve movie).lower j ≤ _ ∧
        (projectedLatticeBox (pack run).reserve movie).upper j - (projectedLatticeBox (B p) movie).upper j ≤ _ at hg
      push_cast at hc ⊢
      exact ⟨by omega, by omega⟩



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_mixedCapCollars_of_footprints_four_p2mProof_967db2bde6a2 := @ContinuousRectangleTilings.TwoAxisCondition.exists_mixedCapCollars_of_footprints_four_p2mProof_967db2bde6a2
