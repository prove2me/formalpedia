-- Prove2me | Theorems.hex_04.hex_81.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_uniform_unrestrictedContinuingFamily_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_unrestrictedContinuingFamily_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T13:11:26.162292+00:00
-- url     : https://prove2.me/theorems/0481f836-e89c-5c6b-9667-7045ef56a276
-- title:
--   Uniform continuing-rod enclosures and positive shells
-- statement:
--   For a separated family of continuing rods around a phase window, construct boundedly enlarged enclosures with the prescribed clipped phases and transverse grid endpoints. The enclosures retain separation from one another and the registered boxes, and the extruded shell between their union and the literal rods has a positive tiling.
-- source:
--   Lean project Theorems/RectangleTilingsUniformContinuingFamily.lean, lines 16–145. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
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
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Choose genuine phase-aligned continuing enclosures before the
native spine. Every protected object is an actual key in the finite
registry (for example all parked terminal footprints). The positive
shell is exactly the original raw union removed from these enclosures. -/

set_option autoImplicit false
set_option maxHeartbeats 5300000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_unrestrictedContinuingFamily_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    ∀ mesh : ℕ, 0 < mesh → (M : ℕ) ∣ mesh →
    ∀ (A : HalfOpenLatticeBox 3) (movie : Fin 4) (target : Fin 3)
      (gridPhase : Site 3) (time : ℤ) (height : ℕ) (start finish phase : ℤ)
      (bound gap registeredGap capDepth : ℕ),
    let growth := C + 3 * mesh + 2 * capDepth + (C + (M : ℕ)) + (M : ℕ) * (C + 1)
    ∀ {ι κ : Type} (I : Finset ι) (R : ι → HalfOpenLatticeBox 3) (own helper : ι → Fin 3)
      (J : Finset κ) (registered : κ → HalfOpenLatticeBox 3),
    C ≤ height → (M : ℕ) ∣ height →
    A.lower target ≤ start → finish ≤ A.upper target → start ≤ finish →
    start ≡ phase [ZMOD (M : ℤ)] → finish ≡ phase [ZMOD (M : ℤ)] →
    (∀ p ∈ I, (R p).IsNestedIn A) →
    (∀ p ∈ I, ∀ j, (C : ℤ) ≤ (R p).upper j - (R p).lower j) →
    (∀ p ∈ I, (M : ℤ) ∣ (R p).upper (own p) - (R p).lower (own p)) →
    (∀ p ∈ I, ∀ j ≠ own p, (R p).upper j - (R p).lower j ≤ (bound : ℤ)) →
    (∀ p ∈ I, helper p ≠ own p ∧ helper p ≠ target ∧
      A.lower (helper p) < (R p).lower (helper p) ∧ (R p).upper (helper p) < A.upper (helper p)) →
    (∀ p ∈ I, ∀ j,
      ((R p).lower j = A.lower j ∨ (C : ℤ) ≤ (R p).lower j - A.lower j) ∧
      ((R p).upper j = A.upper j ∨ (C : ℤ) ≤ A.upper j - (R p).upper j)) →
    (∀ p ∈ I, ((C + 3 * mesh : ℕ) : ℤ) ≤ (R p).lower (helper p) - A.lower (helper p) ∧
      ((C + 3 * mesh : ℕ) : ℤ) ≤ A.upper (helper p) - (R p).upper (helper p)) →
    (∀ p ∈ I, ∀ j ≠ target,
      ((C + 3 * mesh : ℕ) : ℤ) ≤ (R p).lower j - A.lower j ∨
      ((C + 3 * mesh : ℕ) : ℤ) ≤ A.upper j - (R p).upper j) →
    2 * (((M : ℕ) * (C + 1) : ℕ) : ℤ) ≤ finish - start →
    start - A.lower target ≤ (capDepth : ℤ) → A.upper target - finish ≤ (capDepth : ℤ) →
    ((I : Set ι).Pairwise fun p q => (R p).SeparatedBy (R q) ((gap + growth + growth : ℕ) : ℤ)) →
    (∀ p ∈ I, ∀ q ∈ J, (R p).SeparatedBy (registered q) ((registeredGap + growth : ℕ) : ℤ)) →
    ∃ E : ι → HalfOpenLatticeBox 3,
      (∀ p ∈ I, (R p).IsNestedIn (E p) ∧ (E p).IsNestedIn A ∧
        max start ((E p).lower target) ≡ phase [ZMOD (M : ℤ)] ∧
        min finish ((E p).upper target) ≡ phase [ZMOD (M : ℤ)] ∧
        (((E p).upper target ≤ A.lower target ∨ start ≤ (E p).lower target) ∨
          (E p).lower target ≤ A.lower target ∧ start ≤ (E p).upper target) ∧
        (((E p).upper target ≤ finish ∨ A.upper target ≤ (E p).lower target) ∨
          (E p).lower target ≤ finish ∧ A.upper target ≤ (E p).upper target) ∧
        (M : ℤ) ∣ (E p).upper (helper p) - (E p).lower (helper p)) ∧
      (∀ p ∈ I, ∀ j ≠ target,
        (E p).lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (gridPhase j) mesh ∧
        (E p).upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (gridPhase j) mesh ∧
        (A.lower j < (E p).lower j ∨ (E p).upper j < A.upper j)) ∧
      (∀ p ∈ I, ProjectedRodExterior.NonspanningTwo A (E p)) ∧
      (∀ p ∈ I, ∀ j,
        (R p).lower j - (E p).lower j < (growth : ℤ) ∧ (E p).upper j - (R p).upper j < (growth : ℤ)) ∧
      (∀ p ∈ I, ∀ j ≠ own p, (E p).upper j - (E p).lower j ≤ ((bound + growth + growth : ℕ) : ℤ)) ∧
      ((I : Set ι).Pairwise fun p q => (E p).SeparatedBy (E q) (gap : ℤ)) ∧
      (∀ p ∈ I, ∀ q ∈ J, (E p).SeparatedBy (registered q) (registeredGap : ℤ)) ∧
      (I.biUnion fun p => (R p).finsetCells) ⊆ (I.biUnion fun p => (E p).finsetCells) ∧
      FiniteRegionTiling P (extrudedRegion movie time height
        ((I.biUnion fun p => (E p).finsetCells) \ (I.biUnion fun p => (R p).finsetCells))) := by sorry
