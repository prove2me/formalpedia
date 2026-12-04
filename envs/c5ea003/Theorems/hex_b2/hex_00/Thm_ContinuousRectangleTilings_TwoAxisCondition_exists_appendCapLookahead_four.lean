-- Prove2me | Theorems.hex_b2.hex_00.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_appendCapLookahead_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_appendCapLookahead_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T10:04:19.828841+00:00
-- url     : https://prove2.me/theorems/b200c13a-a94c-5d4f-bfac-355237b3ecef
-- title:
--   Appending positive no-outlet cap reservations
-- statement:
--   Extend a mixed cap collar family by a disjoint collection of neutral lookahead enclosures with two periodic widths. The old collars keep their outer boxes and individual port counts, each new enclosure has no outlet and empty physical stock, and the overall physical omission set is identical.
-- source:
--   Lean project Theorems/RectangleTilingsAppendCapLookahead.lean, lines 14–156. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Add a neighboring event's temporary enclosures to the actual
mixed cap. The physical projected omission remains unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 4100000

noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_appendCapLookahead_four {P : Finset (Box 4)} (hP : TwoAxisCondition P)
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
        (∀ q ∈ J, (F₀ q).finsetCells = ∅) := by sorry
