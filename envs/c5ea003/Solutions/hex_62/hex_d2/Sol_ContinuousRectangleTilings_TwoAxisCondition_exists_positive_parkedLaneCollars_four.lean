-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_positive_parkedLaneCollars_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:55:10.687481+00:00
-- url     : https://prove2.me/submissions/b3d8ccd2-e016-4c99-aed8-5fa9c8e8851c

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
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_46.hex_9d.Def_RectangleTilingsDirectionalBandFootprints
import Theorems.hex_45.hex_4c.Thm_ContinuousRectangleTilings_exists_periodicLaneEnclosure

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

/-! Simultaneous bounded-reach all-period collars for the actual parked lanes. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

/-- Normal spans may be arbitrarily long and have different axes.
Only short-side widths enter the uniform reach. Every positive shell
is derived from the raw one-period lane, with no all-period input
assumption. The result can feed the later separated run-cap collars. -/
theorem TwoAxisCondition.exists_positive_parkedLaneCollars_four_p2mProof_533def9863ed {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (movie : Fin 4) :
    ∃ cutoff : ℕ, ∀ {ι : Type*} (I : Finset ι) (ambient : HalfOpenLatticeBox 3)
      (lane : ι → PeriodicMovieClip M movie) (padding margin bound gap : ℕ),
      cutoff ≤ padding → 0 < bound →
      (∀ p ∈ I, (lane p).footprint.IsNestedIn ambient) →
      (∀ p ∈ I, ∀ j, (cutoff : ℤ) ≤ (lane p).footprint.upper j - (lane p).footprint.lower j) →
      (∀ p ∈ I, ∀ j ≠ (lane p).normal,
        (lane p).footprint.upper j - (lane p).footprint.lower j ≤ (bound : ℤ)) →
      (∀ p ∈ I, ∀ j ≠ (lane p).normal, (bound : ℤ) < ambient.upper j - ambient.lower j) →
      (∀ p ∈ I, ∀ j ≠ (lane p).normal,
        ((lane p).footprint.lower j = ambient.lower j ∨ ((padding + (M : ℕ) + margin : ℕ) : ℤ) ≤
          (lane p).footprint.lower j - ambient.lower j) ∧
        ((lane p).footprint.upper j = ambient.upper j ∨ ((padding + (M : ℕ) + margin : ℕ) : ℤ) ≤
          ambient.upper j - (lane p).footprint.upper j)) →
      ((I : Set ι).Pairwise fun p q => (lane p).footprint.SeparatedBy (lane q).footprint
        (((gap + 2 * (bound + 2 * padding + (M : ℕ)) : ℕ) : ℤ))) →
      ∃ R : ι → HalfOpenLatticeBox 3,
        (∀ p ∈ I, (lane p).footprint.IsNestedIn (R p) ∧ (R p).IsNestedIn ambient) ∧
        (∀ p ∈ I, (R p).lower (lane p).normal = (lane p).footprint.lower (lane p).normal ∧
          (R p).upper (lane p).normal = (lane p).footprint.upper (lane p).normal) ∧
        (∀ p ∈ I, ∀ j, (M : ℤ) ∣ (R p).upper j - (R p).lower j) ∧
        (∀ p ∈ I, ∀ j ≠ (lane p).normal,
          (R p).upper j - (R p).lower j ≤ ((bound + 2 * padding + (M : ℕ) : ℕ) : ℤ)) ∧
        (∀ p ∈ I, ∀ j,
          (lane p).footprint.lower j - (R p).lower j ≤ ((bound + 2 * padding + (M : ℕ) : ℕ) : ℤ) ∧
            (R p).upper j - (lane p).footprint.upper j ≤ ((bound + 2 * padding + (M : ℕ) : ℕ) : ℤ)) ∧
        (∀ p ∈ I, ∀ j ≠ (lane p).normal,
          ((R p).lower j = ambient.lower j ∨ (margin : ℤ) ≤ (R p).lower j - ambient.lower j) ∧
          ((R p).upper j = ambient.upper j ∨ (margin : ℤ) ≤ ambient.upper j - (R p).upper j)) ∧
        ((I : Set ι).Pairwise fun p q => (R p).SeparatedBy (R q) (gap : ℤ)) ∧
        (∀ (start : ℤ) (height : ℕ), (M : ℕ) ∣ height →
          FiniteRegionTiling P (extrudedRegion movie start height
            (I.biUnion fun p => (R p).finsetCells \ (lane p).footprint.finsetCells))) := by
  obtain ⟨cutoff, shell⟩ := hP.exists_positive_periodicLaneAnnulus_four M hM movie
  refine ⟨cutoff, ?_⟩
  intro ι I ambient lane padding margin bound gap hCutoff hBoundPositive hNested hMin hBound hRoom hGap hPair
  have make (p : ↥I) := exists_periodicLaneEnclosure ambient (lane p).footprint (lane p).normal M
    padding margin bound hBoundPositive (hNested p p.property) (lane p).periodic
    (hBound p p.property) (hRoom p p.property) (hGap p p.property)
  choose enclosure hInner hOuter hLow hHigh hPer hWidth hBuffer hGrow hWall using make
  let R (p : ι) := if hp : p ∈ I then enclosure ⟨p, hp⟩ else (lane p).footprint
  have hR (p : ι) (hp : p ∈ I) : R p = enclosure ⟨p, hp⟩ := dif_pos hp
  let reach := bound + 2 * padding + (M : ℕ)
  have hGrowth (p : ι) (hp : p ∈ I) (j : Fin 3) :
      (lane p).footprint.lower j - (R p).lower j ≤ (reach : ℤ) ∧
        (R p).upper j - (lane p).footprint.upper j ≤ (reach : ℤ) := by
    rw [hR p hp]
    exact hGrow ⟨p, hp⟩ j
  have hSeparate : (I : Set ι).Pairwise fun p q => (R p).SeparatedBy (R q) (gap : ℤ) := by
    intro p hp q hq hn
    have hh := hPair hp hq hn
    have he : (((gap + 2 * (bound + 2 * padding + (M : ℕ)) : ℕ) : ℤ)) =
        (gap : ℤ) + (reach : ℤ) + (reach : ℤ) := by dsimp only [reach]; push_cast; ring
    rw [he] at hh
    exact hh.expanded_both (hGrowth p hp) (hGrowth q hq)
  refine ⟨R, ?_, ?_, ?_, ?_, hGrowth, ?_, hSeparate, ?_⟩
  · intro p hp
    rw [hR p hp]
    exact ⟨hInner _, hOuter _⟩
  · intro p hp
    rw [hR p hp]
    exact ⟨hLow _, hHigh _⟩
  · intro p hp
    rw [hR p hp]
    exact hPer _
  · intro p hp
    rw [hR p hp]
    exact hWidth ⟨p, hp⟩
  · intro p hp
    rw [hR p hp]
    exact hWall ⟨p, hp⟩
  · intro start height hHeight
    rw [extrudedRegion_biUnion]
    apply FiniteRegionTiling.biUnion
    · intro p hp q hq hn
      exact extrudedRegion_disjoint movie start height
        (((hSeparate hp hq hn).disjoint_finsetCells (Int.natCast_nonneg gap)).mono
          Finset.sdiff_subset Finset.sdiff_subset)
    · intro p hp
      rw [hR p hp]
      exact shell _ _ (lane p).normal (hInner _) (hMin p hp)
        (fun j => ((hBuffer ⟨p, hp⟩ j).1).imp id
          (fun hh => (Int.ofNat_le.mpr hCutoff).trans hh))
        (fun j => ((hBuffer ⟨p, hp⟩ j).2).imp id
          (fun hh => (Int.ofNat_le.mpr hCutoff).trans hh))
        (lane p).periodic (fun j _ => hPer _ j) start height hHeight

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_positive_parkedLaneCollars_four_p2mProof_533def9863ed := @ContinuousRectangleTilings.TwoAxisCondition.exists_positive_parkedLaneCollars_four_p2mProof_533def9863ed
