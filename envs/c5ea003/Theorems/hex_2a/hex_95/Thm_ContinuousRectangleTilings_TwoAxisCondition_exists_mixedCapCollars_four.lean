-- Prove2me | Theorems.hex_2a.hex_95.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_mixedCapCollars_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_mixedCapCollars_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T10:48:38.691636+00:00
-- url     : https://prove2.me/theorems/2a95efdc-ee3c-54ef-8206-8b43ece67818
-- title:
--   Mixed regular and run collars in a cap
-- statement:
--   A separated cap family of bounded regular holes and periodic long run boxes admits positive mixed collars with bounded coordinate growth. The output preserves the exact disjoint-sum owner family, with zero emitting primitives for each long run collar.
-- source:
--   Lean project Theorems/RectangleTilingsMixedCapCollars.lean, lines 45–205. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Definitions.hex_79.hex_af.Def_RectangleTilingsMixedCapCollars
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! A simultaneous physical cap inventory with bounded columns and
literal long run wrappers. -/

set_option autoImplicit false
set_option maxHeartbeats 4800000

noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open StationaryColumnCollar

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_mixedCapCollars_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (radius : ℤ) (hRadius : 0 ≤ radius) (pad : ℕ) :
    ∃ minimum : ℕ, 0 < minimum ∧
      ∀ {ι κ : Type} (I : Finset ι) (J : Finset κ) (B : HalfOpenLatticeBox 3)
        (F : ι → HalfOpenLatticeBox 3) (R : κ → HalfOpenLatticeBox 3) (normal : κ → Fin 3)
        (start : ℤ) (height W coarse bound : ℕ) (space : ℤ),
      minimum ≤ height → max minimum (max pad coarse) ≤ W → (M : ℕ) ∣ W → 0 ≤ space →
      space + 2 * radius + (M : ℤ) < (W : ℤ) →
      (∀ j, ((bound + 2 * (W + 4 * coarse) + 1 : ℕ) : ℤ) ≤ B.upper j - B.lower j) →
      (∀ p ∈ I, (F p).IsNestedIn B) →
      (∀ p ∈ I, ∀ j, (minimum : ℤ) ≤ (F p).upper j - (F p).lower j ∧
        (F p).upper j - (F p).lower j ≤ (bound : ℤ)) →
      (∀ p ∈ I, ∀ j,
        ((F p).lower j = B.lower j ∨ ((W + max (4 * coarse) pad : ℕ) : ℤ) ≤ (F p).lower j - B.lower j) ∧
        ((F p).upper j = B.upper j ∨ ((W + max (4 * coarse) pad : ℕ) : ℤ) ≤ B.upper j - (F p).upper j)) →
      (∀ p ∈ J, (R p).IsNestedIn B) →
      (∀ p ∈ J, ∀ j, (minimum : ℤ) ≤ (R p).upper j - (R p).lower j) →
      (∀ p ∈ J, ∀ j ≠ normal p, (R p).upper j - (R p).lower j ≤ (bound : ℤ)) →
      (∀ p ∈ J, ∀ j, (M : ℤ) ∣ (R p).upper j - (R p).lower j) →
      (∀ p ∈ J, ∀ j, let need : ℤ := ((if j = normal p then minimum else W + 4 * coarse : ℕ) : ℤ)
        ((R p).lower j = B.lower j ∨ need ≤ (R p).lower j - B.lower j) ∧
        ((R p).upper j = B.upper j ∨ need ≤ B.upper j - (R p).upper j)) →
      let raw := Sum.elim F R
      ((I.disjSum J : Set (ι ⊕ κ)).Pairwise fun p q => (raw p).SeparatedBy (raw q)
        (((6 * coarse + 1) + 2 * (W + 4 * coarse) : ℕ) : ℤ)) →
      ∃ C : MixedCapCollars P M movie B (I.disjSum J) raw start height pad coarse radius space,
        C.GrowsWithin ((W + 4 * coarse : ℕ) : ℤ) ∧
          ∀ p (hp : p ∈ J), (C.collars ⟨.inr p, Finset.inr_mem_disjSum.mpr hp⟩).count = 0 := by sorry
