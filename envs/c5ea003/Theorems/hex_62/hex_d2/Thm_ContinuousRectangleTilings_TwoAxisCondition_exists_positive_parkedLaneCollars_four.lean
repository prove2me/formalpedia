-- Prove2me | Theorems.hex_62.hex_d2.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positive_parkedLaneCollars_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_positive_parkedLaneCollars_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T12:51:56.04146+00:00
-- url     : https://prove2.me/theorems/62d20589-4da8-535d-a23d-9309c2aa85c9
-- title:
--   Positive periodic collars for a bank of parked lanes
-- statement:
--   For a family of actual periodic lanes, construct separated periodic enclosures with unchanged normal endpoints, bounded short widths and controlled wall margins. For every period-multiple height, the union of their literal extruded annuli has a positive tiling.
-- source:
--   Lean project Theorems/RectangleTilingsParkedLaneCollars.lean, lines 14–104. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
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
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Simultaneous bounded-reach all-period collars for the actual parked lanes. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped Classical

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_positive_parkedLaneCollars_four {P : Finset (Box 4)}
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
            (I.biUnion fun p => (R p).finsetCells \ (lane p).footprint.finsetCells))) := by sorry
