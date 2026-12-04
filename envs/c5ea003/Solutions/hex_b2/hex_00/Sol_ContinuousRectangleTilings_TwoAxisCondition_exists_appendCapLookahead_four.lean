-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_appendCapLookahead_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:04:50.185269+00:00
-- url     : https://prove2.me/submissions/1bf80ff2-ca80-4370-b3a0-22038072643e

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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_58.hex_5a.Def_RectangleTilingsCapDirectShell
import Definitions.hex_79.hex_af.Def_RectangleTilingsMixedCapCollars
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Restore a cap lookahead enclosure without introducing any port within it. -/

set_option autoImplicit false

noncomputable section

namespace ContinuousRectangleTilings

/-- A lookahead box has an actually empty inner region. The cap fills
its entire volume positively through arbitrary fat heights. The inset
choice retains the same separation interface as a physical collar. -/
theorem TwoAxisCondition.exists_positive_capLookaheadCollar_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ cutoff : ℕ, ∀ (B E : HalfOpenLatticeBox 3) (movie : Fin 4) (start : ℤ) (height : ℕ)
      (radius space : ℤ), cutoff ≤ height → E.IsNestedIn B → 0 ≤ space →
      (∀ j, (cutoff : ℤ) ≤ E.upper j - E.lower j ∧ 2 * space ≤ E.upper j - E.lower j) →
      (∃ i j, (i : Fin 3) ≠ j ∧ (M : ℤ) ∣ E.upper i - E.lower i ∧
        (M : ℤ) ∣ E.upper j - E.lower j) →
      ∃ F : HalfOpenLatticeBox 3, F.IsNestedIn E ∧ F.finsetCells = ∅ ∧
        (∀ Q : HalfOpenLatticeBox 3, Q.SeparatedBy E 0 → Q.SeparatedBy F space) ∧
        ∃ S : CapCollarPrimitives P M movie start height radius space E F, S.count = 0 := by
  obtain ⟨cutoff, fill⟩ := exists_twoPeriodicBoxTiling_threshold_four hP M hM
  refine ⟨cutoff, ?_⟩
  intro B E movie start height radius space hHeight hEB hSpace hWide hPeriod
  obtain ⟨i, j, hij, hi, hj⟩ := hPeriod
  let center (j : Fin 3) := E.lower j + space
  let F : HalfOpenLatticeBox 3 := ⟨center, center⟩
  have hN (j : Fin 3) : E.lower j ≤ F.lower j ∧ F.lower j ≤ F.upper j ∧ F.upper j ≤ E.upper j := by
    have hw := (hWide j).2
    change E.lower j ≤ E.lower j + space ∧ E.lower j + space ≤ E.lower j + space ∧
      E.lower j + space ≤ E.upper j
    omega
  have hZero : F.finsetCells = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    have h := (F.mem_finsetCells_iff u).mp hu 0
    change center 0 ≤ u 0 ∧ u 0 < center 0 at h
    omega
  have hPositive : FiniteRegionTiling P (extrudedRegion movie start height (E.finsetCells \ F.finsetCells)) := by
    rw [hZero, Finset.sdiff_empty, extrudedRegion_box]
    apply fill
    · intro j
      obtain h | ⟨q, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
      · subst j
        simpa only [extrudedBox_normal_lower, extrudedBox_normal_upper, add_sub_cancel_left] using
          Int.ofNat_le.mpr hHeight
      · simpa only [extrudedBox_transverse_lower, extrudedBox_transverse_upper] using (hWide q).1
    · exact ⟨movie.succAbove i, movie.succAbove j, fun e => hij (Fin.succAbove_right_injective e),
        by simpa only [extrudedBox_transverse_lower, extrudedBox_transverse_upper] using hi,
        by simpa only [extrudedBox_transverse_lower, extrudedBox_transverse_upper] using hj⟩
  have hFperiod : (M : ℤ) ∣ F.upper 0 - F.lower 0 := by
    change (M : ℤ) ∣ center 0 - center 0
    rw [sub_self]
    exact dvd_zero _
  refine ⟨F, hN, hZero, ?_, CapCollarPrimitives.of_periodicShell E F hN ⟨0, hFperiod⟩ ⟨i, hi⟩ hPositive, rfl⟩
  intro Q hOutside
  obtain ⟨j, hj⟩ := hOutside
  refine ⟨j, ?_⟩
  change Q.upper j + space ≤ center j ∨ center j + space ≤ Q.lower j
  dsimp only [center]
  have h := (hWide j).2
  exact hj.imp (fun he => by omega) (fun he => by omega)

end ContinuousRectangleTilings

end

/-! Add a neighboring event's temporary enclosures to the actual
mixed cap. The physical projected omission remains unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 4100000

noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_appendCapLookahead_four_p2mProof_188383e1d797 {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ cutoff : ℕ,
      ∀ {ι κ : Type} {movie : Fin 4} {B : HalfOpenLatticeBox 3}
        {I : Finset ι} {F : ι → HalfOpenLatticeBox 3} {start : ℤ} {height pad coarse : ℕ} {radius space : ℤ}
        (X : MixedCapCollars P M movie B I F start height pad coarse radius space)
        (J : Finset κ) (E : κ → HalfOpenLatticeBox 3),
      cutoff ≤ height → 0 ≤ space →
      (∀ p ∈ J, (E p).IsNestedIn B) →
      (∀ p ∈ J, ∀ j, (cutoff : ℤ) ≤ (E p).upper j - (E p).lower j ∧
        2 * space ≤ (E p).upper j - (E p).lower j ∧
        ((max pad coarse : ℕ) : ℤ) ≤ (E p).upper j - (E p).lower j) →
      (∀ p ∈ J, ∃ i j, (i : Fin 3) ≠ j ∧ (M : ℤ) ∣ (E p).upper i - (E p).lower i ∧
        (M : ℤ) ∣ (E p).upper j - (E p).lower j) →
      (∀ p ∈ J, ProjectedRodExterior.NonspanningTwo B (E p)) →
      (∀ p ∈ J, ∀ j, (E p).lower j = B.lower j ∨ 4 * (coarse : ℤ) ≤ (E p).lower j - B.lower j) →
      (∀ p ∈ J, ∀ j, (E p).upper j = B.upper j ∨ 4 * (coarse : ℤ) ≤ B.upper j - (E p).upper j) →
      ((J : Set κ).Pairwise fun p q => (E p).SeparatedBy (E q) (6 * (coarse : ℤ) + 1)) →
      (∀ p ∈ I, ∀ q ∈ J, (X.outer p).SeparatedBy (E q) (6 * (coarse : ℤ) + 1)) →
      ∃ F₀ : κ → HalfOpenLatticeBox 3,
      ∃ Y : MixedCapCollars P M movie B (I.disjSum J) (Sum.elim F F₀) start height pad coarse radius space,
        (I.disjSum J).biUnion (fun p => ((Sum.elim F F₀) p).finsetCells) = I.biUnion (fun p => (F p).finsetCells) ∧
        (∀ p, Y.outer (.inl p) = X.outer p) ∧
        (∀ q, Y.outer (.inr q) = E q) ∧
        (∀ q (hq : q ∈ J), (Y.collars ⟨.inr q, Finset.inr_mem_disjSum.mpr hq⟩).count = 0) ∧
        (∀ q : ↥I, (Y.collars ⟨.inl q.val, Finset.inl_mem_disjSum.mpr q.property⟩).count = (X.collars q).count) ∧
        (∀ q ∈ J, (F₀ q).finsetCells = ∅) := by
  classical
  obtain ⟨cutoff, fill⟩ := hP.exists_positive_capLookaheadCollar_four M hM
  refine ⟨cutoff, ?_⟩
  intro ι κ movie B I F start height pad coarse radius space X J E hHeight hSpace hNest hWide hPeriod hNonspan hLow hUp
    hPair hApart
  have hLocal (p : ↥J) := fill B (E p) movie start height radius space hHeight (hNest p p.property)
    hSpace (fun j => ⟨(hWide p p.property j).1, (hWide p p.property j).2.1⟩) (hPeriod p p.property)
  choose center hCenter hEmpty hProtect D hNone using hLocal
  let F₀ (p : κ) := if hp : p ∈ J then center ⟨p, hp⟩ else E p
  have hF (p : κ) (hp : p ∈ J) : F₀ p = center ⟨p, hp⟩ := dif_pos hp
  let collars (p : ↥(I.disjSum J)) :
      CapCollarPrimitives P M movie start height radius space
        ((Sum.elim X.outer E) p.val) ((Sum.elim F F₀) p.val) := by
    obtain ⟨p, hp⟩ := p
    cases p with
    | inl p => exact X.collars ⟨p, Finset.inl_mem_disjSum.mp hp⟩
    | inr p =>
        have hq := Finset.inr_mem_disjSum.mp hp
        change CapCollarPrimitives P M movie start height radius space (E p) (F₀ p)
        exact (hF p hq).symm ▸ D ⟨p, hq⟩
  have hCount (q : κ) (hq : q ∈ J) : (collars ⟨.inr q, Finset.inr_mem_disjSum.mpr hq⟩).count = 0 := by
    have unchanged {C₁ C₂ : HalfOpenLatticeBox 3} (h : C₁ = C₂)
        (S : CapCollarPrimitives P M movie start height radius space (E q) C₁) :
        (h ▸ S).count = S.count := by cases h; rfl
    exact (unchanged (hF q hq).symm _).trans (hNone ⟨q, hq⟩)
  have hRead : (I.disjSum J).biUnion (fun p => ((Sum.elim F F₀) p).finsetCells) =
      I.biUnion (fun p => (F p).finsetCells) := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_disjSum]
    constructor
    · rintro ⟨p, (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩), hu⟩
      · exact ⟨q, hq, hu⟩
      · change u ∈ (F₀ q).finsetCells at hu
        rw [hF q hq, hEmpty] at hu
        simp at hu
    · rintro ⟨q, hq, hu⟩
      exact ⟨Sum.inl q, Or.inl ⟨q, hq, rfl⟩, hu⟩
  let Y : MixedCapCollars P M movie B (I.disjSum J) (Sum.elim F F₀) start height pad coarse radius space := {
    outer := Sum.elim X.outer E
    inner := by
      intro p hp
      cases p with
      | inl p => exact X.inner p (Finset.inl_mem_disjSum.mp hp)
      | inr p =>
          have hq := Finset.inr_mem_disjSum.mp hp
          change (F₀ p).IsNestedIn (E p)
          rw [hF p hq]
          exact hCenter ⟨p, hq⟩
    nested := by
      intro p hp
      cases p with
      | inl p => exact X.nested p (Finset.inl_mem_disjSum.mp hp)
      | inr p => exact hNest p (Finset.inr_mem_disjSum.mp hp)
    fat := by
      intro p hp j
      cases p with
      | inl p => exact X.fat p (Finset.inl_mem_disjSum.mp hp) j
      | inr p => exact (hWide p (Finset.inr_mem_disjSum.mp hp) j).2.2
    nonspanning := by
      intro p hp
      cases p with
      | inl p => exact X.nonspanning p (Finset.inl_mem_disjSum.mp hp)
      | inr p => exact hNonspan p (Finset.inr_mem_disjSum.mp hp)
    wall_lower := by
      intro p hp j
      cases p with
      | inl p => exact X.wall_lower p (Finset.inl_mem_disjSum.mp hp) j
      | inr p => exact hLow p (Finset.inr_mem_disjSum.mp hp) j
    wall_upper := by
      intro p hp j
      cases p with
      | inl p => exact X.wall_upper p (Finset.inl_mem_disjSum.mp hp) j
      | inr p => exact hUp p (Finset.inr_mem_disjSum.mp hp) j
    separated := by
      intro p hp q hq hn
      cases p with
      | inl p =>
        cases q with
        | inl q => exact X.separated (Finset.inl_mem_disjSum.mp hp) (Finset.inl_mem_disjSum.mp hq) (fun h => hn (congrArg Sum.inl h))
        | inr q => exact hApart p (Finset.inl_mem_disjSum.mp hp) q (Finset.inr_mem_disjSum.mp hq)
      | inr p =>
        cases q with
        | inl q =>
            obtain ⟨j, h⟩ := hApart q (Finset.inl_mem_disjSum.mp hq) p (Finset.inr_mem_disjSum.mp hp)
            exact ⟨j, h.symm⟩
        | inr q => exact hPair (Finset.inr_mem_disjSum.mp hp) (Finset.inr_mem_disjSum.mp hq) (fun h => hn (congrArg Sum.inr h))
    collars := collars
    port_wall := by
      intro q p
      obtain ⟨q, hq⟩ := q
      cases q with
      | inl q => exact X.port_wall ⟨q, Finset.inl_mem_disjSum.mp hq⟩ p
      | inr q =>
          have h := p.isLt
          have hz := hCount q (Finset.inr_mem_disjSum.mp hq)
          omega
    port_width := by
      intro q p
      obtain ⟨q, hq⟩ := q
      cases q with
      | inl q => exact X.port_width ⟨q, Finset.inl_mem_disjSum.mp hq⟩ p
      | inr q =>
          have h := p.isLt
          have hz := hCount q (Finset.inr_mem_disjSum.mp hq)
          omega
    outside := by
      intro p hp Q hQ hQP hSep
      cases p with
      | inl p => exact X.outside p (Finset.inl_mem_disjSum.mp hp) Q hQ hQP hSep
      | inr p =>
          have hq := Finset.inr_mem_disjSum.mp hp
          change Q.SeparatedBy (F₀ p) space
          rw [hF p hq]
          exact hProtect ⟨p, hq⟩ Q hSep
  }
  exact ⟨F₀, Y, hRead, fun _ => rfl, fun _ => rfl, hCount, fun _ => rfl, fun q hq => (hF q hq).symm ▸ hEmpty ⟨q, hq⟩⟩

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_appendCapLookahead_four_p2mProof_188383e1d797 := @ContinuousRectangleTilings.TwoAxisCondition.exists_appendCapLookahead_four_p2mProof_188383e1d797
