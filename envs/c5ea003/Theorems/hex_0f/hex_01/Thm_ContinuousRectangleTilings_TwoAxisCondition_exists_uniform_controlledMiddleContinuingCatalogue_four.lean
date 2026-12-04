-- Prove2me | Theorems.hex_0f.hex_01.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_uniform_controlledMiddleContinuingCatalogue_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_controlledMiddleContinuingCatalogue_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T13:16:58.276215+00:00
-- url     : https://prove2.me/theorems/0f017cdd-cd00-5801-afce-4d399c9d7b62
-- title:
--   A controlled catalogue of middle continuing sources
-- statement:
--   Above a uniform period cutoff, the literal raw continuing sources of the middle band admit a controlled phase catalogue when their short directions, normal endpoints, pair clearances and registry gaps meet the selected loss and grid bounds.
-- source:
--   Lean project Theorems/RectangleTilingsControlledMiddleContinuingCatalogue.lean, lines 35–133. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192).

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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_e0.hex_f6.Def_RectangleTilingsControlledMiddleContinuingCatalogue
import Definitions.hex_2b.hex_19.Def_RectangleTilingsSelectedLiteralPhaseWindow
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Actual continuing enclosures selected before the counted native spine.
Early normal wall gaps are independent of the late mesh. Near walls and
phase cuts are absorbed into the enclosure; the original raw union remains
literal. The full phase-cap and registry metadata are retained. -/

set_option autoImplicit false
set_option maxHeartbeats 15000000
noncomputable section
section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings
open scoped Classical

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_controlledMiddleContinuingCatalogue_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) :
    ∃ cutoff : ℕ, 0 < cutoff ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    ∀ C fine : ℕ, 0 < fine → (M : ℕ) ∣ fine → 4 * C ≤ fine →
    ∀ {ι κ : Type} (A : HalfOpenLatticeBox 3) (I : Finset ι) (raw : ι → HalfOpenLatticeBox 3)
      (own helper : ι → Fin 3) (J : Finset κ) (registered : κ → HalfOpenLatticeBox 3)
      (movie : Fin 4) (r : CollectorPhaseGroup M) (pad : ℕ) (window : SelectedLiteralPhaseWindow A r pad)
      (time : ℤ) (height bound registeredGap earlyGap : ℕ),
    let loss := cutoff + 3 * fine + 2 * (pad + (M : ℕ)) + (cutoff + (M : ℕ)) + (M : ℕ) * (cutoff + 1)
    cutoff ≤ height → (M : ℕ) ∣ height →
    (∀ j ≠ r.1, (fine : ℤ) ≤ A.upper j - A.lower j) →
    2 * (((M : ℕ) * (cutoff + 1) : ℕ) : ℤ) ≤ window.finish - window.start →
    (∀ p ∈ I, (raw p).IsNestedIn A) →
    (∀ p ∈ I, ∀ j, (cutoff : ℤ) ≤ (raw p).upper j - (raw p).lower j) →
    (∀ p ∈ I, (M : ℤ) ∣ (raw p).upper (own p) - (raw p).lower (own p)) →
    (∀ p ∈ I, ∀ j ≠ own p, (raw p).upper j - (raw p).lower j ≤ (bound : ℤ)) →
    (∀ p ∈ I, helper p ≠ own p ∧ helper p ≠ r.1) →
    (∀ p ∈ I,
      ((raw p).lower (own p) = A.lower (own p) ∨ (cutoff : ℤ) ≤ (raw p).lower (own p) - A.lower (own p)) ∧
      ((raw p).upper (own p) = A.upper (own p) ∨ (cutoff : ℤ) ≤ A.upper (own p) - (raw p).upper (own p))) →
    (∀ p ∈ I, own p ≠ r.1 →
      ((cutoff + 3 * fine : ℕ) : ℤ) ≤ (raw p).lower (own p) - A.lower (own p) ∨
      ((cutoff + 3 * fine : ℕ) : ℤ) ≤ A.upper (own p) - (raw p).upper (own p)) →
    (∀ p ∈ I, ∀ j ≠ own p,
      ((3 * fine + earlyGap + loss : ℕ) : ℤ) ≤ (raw p).lower j - A.lower j ∧
      ((3 * fine + earlyGap + loss : ℕ) : ℤ) ≤ A.upper j - (raw p).upper j) →
    ((I : Set ι).Pairwise fun p q => (raw p).SeparatedBy (raw q) ((6 * C + 1 + loss + loss : ℕ) : ℤ)) →
    (∀ p ∈ I, ∀ q ∈ J, (raw p).SeparatedBy (registered q) ((registeredGap + loss : ℕ) : ℤ)) →
    Nonempty (ControlledMiddleContinuingCatalogue P M movie A I raw own J registered r window time height
      C fine registeredGap loss bound earlyGap) := by sorry
