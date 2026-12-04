-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_separated_periodicRunCapCollars_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:43:30.015871+00:00
-- url     : https://prove2.me/submissions/2f7dbd89-b4e9-4bc0-8e5e-2799a068d627

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_46.hex_9d.Def_RectangleTilingsDirectionalBandFootprints
import Theorems.hex_c0.hex_c5.Thm_ContinuousRectangleTilings_exists_runCapCollarBox

/-! Extending the base of a run wrapper with positive cap space keeps
its original normal endpoints available for the eventual restoration. -/

set_option autoImplicit false

noncomputable section

namespace ContinuousRectangleTilings



/-- A nested port outside the extended reserve has the requested
separation from the actual inner wrapper in the same direction. -/
theorem HalfOpenLatticeBox.SeparatedBy.protected_runCapCollar {ambient inner outer Q : HalfOpenLatticeBox 3}
    {pad : ℤ} (hQ : Q.IsNestedIn ambient) (hPos : ∀ j, Q.lower j < Q.upper j)
    (hPad : ∀ j, (outer.lower j = ambient.lower j ∨ pad ≤ inner.lower j - outer.lower j) ∧
      (outer.upper j = ambient.upper j ∨ pad ≤ outer.upper j - inner.upper j))
    (hApart : Q.SeparatedBy outer 0) : Q.SeparatedBy inner pad := by
  obtain ⟨j, hj⟩ := hApart
  refine ⟨j, ?_⟩
  have hPos' := hPos j
  have hN := hQ j
  obtain ⟨hl, hu⟩ := hPad j
  rcases hj with h | h
  · left
    rcases hl with hl | hl <;> omega
  · right
    rcases hu with hu | hu <;> omega


theorem runCapCollar_width {ambient inner outer : HalfOpenLatticeBox 3} (pad : ℤ)
    (hRoom : ∀ j, pad ≤ ambient.upper j - ambient.lower j)
    (hNested : inner.IsNestedIn outer)
    (hPad : ∀ j, (outer.lower j = ambient.lower j ∨ pad ≤ inner.lower j - outer.lower j) ∧
      (outer.upper j = ambient.upper j ∨ pad ≤ outer.upper j - inner.upper j)) :
    ∀ j, pad ≤ outer.upper j - outer.lower j := by
  intro j
  have h := hNested j
  have hA := hRoom j
  obtain ⟨hl, hu⟩ := hPad j
  rcases hl with hl | hl <;> rcases hu with hu | hu <;> omega

end ContinuousRectangleTilings

end

/-! All-period enclosures and positive shells for genuinely one-period lanes. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings

open StationaryColumnCollar



/-- A parked lane has only its normal side periodic. The checked
three-dimensional neutral-shell filler handles its all-period
enclosure, and the actual periodic movie height lifts that positive
annulus without any assumed periodicity of the raw short widths. -/
theorem TwoAxisCondition.exists_positive_periodicLaneAnnulus_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (movie : Fin 4) :
    ∃ cutoff : ℕ, ∀ (outer inner : HalfOpenLatticeBox 3) (normal : Fin 3),
      inner.IsNestedIn outer → (∀ j, (cutoff : ℤ) ≤ inner.upper j - inner.lower j) →
      (∀ j, inner.lower j - outer.lower j = 0 ∨ (cutoff : ℤ) ≤ inner.lower j - outer.lower j) →
      (∀ j, outer.upper j - inner.upper j = 0 ∨ (cutoff : ℤ) ≤ outer.upper j - inner.upper j) →
      ((M : ℤ) ∣ inner.upper normal - inner.lower normal) →
      (∀ j ≠ normal, (M : ℤ) ∣ outer.upper j - outer.lower j) →
      ∀ (start : ℤ) (height : ℕ), (M : ℕ) ∣ height →
        FiniteRegionTiling P (extrudedRegion movie start height (outer.finsetCells \ inner.finsetCells)) := by
  have hProjected (R : Box 3) (hR : R ∈ ContinuousRectangleTilings.deleteAxisPalette P movie) (j : Fin 3) :
      (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hR
    exact hM Q hQ (movie.succAbove j)
  obtain ⟨cutoff, fill⟩ := (hP.deleteAxisPalette movie).exists_neutral_shell_threshold_three (M : ℕ) hProjected
  refine ⟨cutoff, ?_⟩
  intro outer inner normal hNested hInner hLow hHigh hIPer hOPer start height hPeriod
  have hOuter (j : Fin 3) : (cutoff : ℤ) ≤ outer.upper j - outer.lower j := by
    have hn := hNested j
    have hi := hInner j
    omega
  have hShell := fill outer inner hNested hOuter hInner hLow hHigh
    ⟨normal, normal.succAbove (0 : Fin 2), (Fin.succAbove_ne _ _).symm, hIPer,
      hOPer _ (Fin.succAbove_ne _ _)⟩
  exact hShell.extruded movie start height (fun R hR => (hM R hR movie).trans hPeriod)

end ContinuousRectangleTilings

end

/-! Simultaneous late-clearance collars with period-only movie restoration. -/

set_option autoImplicit false

noncomputable section

namespace ContinuousRectangleTilings

/-- The original inner rods can have only a fixed minimum at normal
endpoints. The enlarged boxes are separated, remain nonspanning in
both transverse directions, and have the later boundary clearance. -/
theorem TwoAxisCondition.exists_separated_periodicRunCapCollars_four_p2mProof_7a0aaa3c369a {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) :
    ∃ cutoff : ℕ, ∀ {ι : Type*} (I : Finset ι) (A : HalfOpenLatticeBox 3)
      (R : ι → HalfOpenLatticeBox 3) (normal : ι → Fin 3) (pad margin bound : ℕ),
      cutoff ≤ pad → (M : ℕ) ∣ pad →
      (∀ j, ((bound + 2 * (pad + margin) + 1 : ℕ) : ℤ) ≤ A.upper j - A.lower j) →
      (∀ p ∈ I, (R p).IsNestedIn A) →
      (∀ p ∈ I, ∀ j, (cutoff : ℤ) ≤ (R p).upper j - (R p).lower j) →
      (∀ p ∈ I, ∀ j ≠ normal p, (R p).upper j - (R p).lower j ≤ (bound : ℤ)) →
      (∀ p ∈ I, ∀ j, (M : ℤ) ∣ (R p).upper j - (R p).lower j) →
      (∀ p ∈ I, ∀ j, let need : ℤ := ((if j = normal p then cutoff else pad + margin : ℕ) : ℤ)
        ((R p).lower j = A.lower j ∨ need ≤ (R p).lower j - A.lower j) ∧
        ((R p).upper j = A.upper j ∨ need ≤ A.upper j - (R p).upper j)) →
      ((I : Set ι).Pairwise fun p q => (R p).SeparatedBy (R q)
        ((1 + 2 * (pad + margin) : ℕ) : ℤ)) →
      ∃ E : ι → HalfOpenLatticeBox 3,
        (∀ p ∈ I, (R p).IsNestedIn (E p) ∧ (E p).IsNestedIn A) ∧
        (∀ p ∈ I, ∀ j, (pad : ℤ) ≤ (E p).upper j - (E p).lower j) ∧
        (∀ p ∈ I, ∀ j ≠ normal p, (M : ℤ) ∣ (E p).upper j - (E p).lower j) ∧
        (∀ p ∈ I, ∀ j,
          ((E p).lower j = A.lower j ∨ (margin : ℤ) ≤ (E p).lower j - A.lower j) ∧
          ((E p).upper j = A.upper j ∨ (margin : ℤ) ≤ A.upper j - (E p).upper j)) ∧
        (∀ p ∈ I, ∀ j, (R p).lower j - (E p).lower j ≤ ((pad + margin : ℕ) : ℤ) ∧
          (E p).upper j - (R p).upper j ≤ ((pad + margin : ℕ) : ℤ)) ∧
        (∀ p ∈ I, ProjectedRodExterior.NonspanningTwo A (E p)) ∧
        ((I : Set ι).Pairwise fun p q => (E p).SeparatedBy (E q) 1) ∧
        (∀ p ∈ I, ∀ Q : HalfOpenLatticeBox 3, Q.IsNestedIn A →
          (∀ j, Q.lower j < Q.upper j) → Q.SeparatedBy (E p) 0 → Q.SeparatedBy (R p) pad) ∧
        (∀ p ∈ I, ∀ (start : ℤ) (height : ℕ), (M : ℕ) ∣ height →
          FiniteRegionTiling P (extrudedRegion movie start height
            ((E p).finsetCells \ (R p).finsetCells))) ∧
        (∀ (start : ℤ) (height : ℕ), (M : ℕ) ∣ height →
          FiniteRegionTiling P (extrudedRegion movie start height
          (I.biUnion fun p => (E p).finsetCells \ (R p).finsetCells))) := by
  classical
  obtain ⟨cutoff, shell⟩ := hP.exists_positive_periodicLaneAnnulus_four M hM movie
  refine ⟨cutoff, ?_⟩
  intro ι I A R normal pad margin bound hCut hPeriod hRoom hNest hMin hBound hPer hFace hPair
  have mk (p : ↥I) := exists_runCapCollarBox A (R p) (normal p) M cutoff pad margin hCut hPeriod
    (hNest p p.property) (hPer p p.property) (fun j => (hFace p p.property j).1)
    (fun j => (hFace p p.property j).2)
  choose E hIn hOut hEPer hShell hGuard hGrow hWall using mk
  let S (p : ι) := if hp : p ∈ I then E ⟨p, hp⟩ else R p
  have hs (p : ι) (hp : p ∈ I) : S p = E ⟨p, hp⟩ := dif_pos hp
  have hGap (p : ι) (hp : p ∈ I) (j : Fin 3) :
      (R p).lower j - (S p).lower j ≤ ((pad + margin : ℕ) : ℤ) ∧
        (S p).upper j - (R p).upper j ≤ ((pad + margin : ℕ) : ℤ) := hs p hp ▸ hGrow ⟨p, hp⟩ j
  have hSep : (I : Set ι).Pairwise fun p q => (S p).SeparatedBy (S q) 1 := by
    intro p hp q hq hpq
    have h := hPair hp hq hpq
    push_cast at h
    have he : (1 : ℤ) + 2 * ((pad : ℤ) + margin) =
        1 + ((pad : ℤ) + margin) + ((pad : ℤ) + margin) := by omega
    rw [he] at h
    exact h.expanded_both (fun j => by simpa only [Nat.cast_add] using hGap p hp j)
      (fun j => by simpa only [Nat.cast_add] using hGap q hq j)
  have hTile (p : ι) (hp : p ∈ I) (start : ℤ) (height : ℕ) (hHeight : (M : ℕ) ∣ height) :
      FiniteRegionTiling P (extrudedRegion movie start height ((S p).finsetCells \ (R p).finsetCells)) := by
    rw [hs p hp]
    exact shell _ _ (normal p) (hIn _) (hMin p hp)
      (fun j => (hShell ⟨p, hp⟩ j).1) (fun j => (hShell ⟨p, hp⟩ j).2)
      (hPer p hp (normal p)) (hEPer ⟨p, hp⟩) start height hHeight
  refine ⟨S, ?_, ?_, ?_, ?_, hGap, ?_, hSep, ?_, hTile, ?_⟩
  · intro p hp
    rw [hs p hp]
    exact ⟨hIn _, hOut _⟩
  · intro p hp j
    rw [hs p hp]
    apply runCapCollar_width (pad : ℤ) ?_ (hIn ⟨p, hp⟩) (hGuard ⟨p, hp⟩)
    intro j
    have h := hRoom j
    push_cast at h
    omega
  · intro p hp
    rw [hs p hp]
    exact hEPer ⟨p, hp⟩
  · intro p hp
    rw [hs p hp]
    exact hWall _
  · intro p hp
    have complement (k : Fin 3) : ∃ i j : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k :=
      (by decide : ∀ k : Fin 3, ∃ i j : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k) k
    obtain ⟨i, j, hij, hin, hjn⟩ := complement (normal p)
    have strict (k : Fin 3) (hkn : k ≠ normal p) :
        A.lower k < (S p).lower k ∨ (S p).upper k < A.upper k := by
      have h := hRoom k
      have hW := hBound p hp k hkn
      have hg := hGap p hp k
      have hN := hOut ⟨p, hp⟩ k
      rw [← hs p hp] at hN
      push_cast at h hg
      omega
    exact ⟨i, j, hij, strict i hin, strict j hjn⟩
  · intro p hp Q hQ hPos hApart
    apply hApart.protected_runCapCollar hQ hPos
    rw [hs p hp]
    exact hGuard _
  · intro start height hHeight
    rw [extrudedRegion_biUnion]
    apply FiniteRegionTiling.biUnion
    · intro p hp q hq hpq
      exact extrudedRegion_disjoint _ _ _ (((hSep hp hq hpq).disjoint_finsetCells (by decide)).mono
        Finset.sdiff_subset Finset.sdiff_subset)
    · exact fun p hp => hTile p hp start height hHeight

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_separated_periodicRunCapCollars_four_p2mProof_7a0aaa3c369a := @ContinuousRectangleTilings.TwoAxisCondition.exists_separated_periodicRunCapCollars_four_p2mProof_7a0aaa3c369a
