-- Prove2me | Theorems.hex_4d.hex_f5.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_separated_periodicRunCapCollars_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_separated_periodicRunCapCollars_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T12:43:04.422436+00:00
-- url     : https://prove2.me/theorems/4df56a7f-a54a-593d-b309-c393a6f1ec3b
-- title:
--   Separated periodic collars for long run reserves
-- statement:
--   A family of separated periodic run reserves has positive cap collars with bounded enlargement and the specified wall guards. The outer boxes remain nonspanning on two axes and are pairwise separated. A box outside a collar has the required clearance from its inner run.
-- source:
--   Lean project Theorems/RectangleTilingsPeriodicRunCapCollars.lean, lines 13–120. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Simultaneous late-clearance collars with period-only movie restoration. -/

set_option autoImplicit false

noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_separated_periodicRunCapCollars_four {P : Finset (Box 4)}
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
          (I.biUnion fun p => (E p).finsetCells \ (R p).finsetCells))) := by sorry
