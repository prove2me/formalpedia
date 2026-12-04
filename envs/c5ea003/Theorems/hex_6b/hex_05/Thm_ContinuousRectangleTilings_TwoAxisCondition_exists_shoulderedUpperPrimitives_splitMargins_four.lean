-- Prove2me | Theorems.hex_6b.hex_05.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_shoulderedUpperPrimitives_splitMargins_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_shoulderedUpperPrimitives_splitMargins_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:38:58.974485+00:00
-- url     : https://prove2.me/theorems/6b05a2ad-889d-5abf-bb06-f337f89fdfe2
-- title:
--   Upper primitives with separate wall and far-end margins
-- statement:
--   Given a bounded auxiliary cover outside the palette collars of the supplied array atoms, and the stated side width, wall and collar hypotheses, the theorem returns upper-cap primitives and a positive direct region. The number of primitives is at most twice the input bound plus six per array atom. Each primitive has at least one end at the required normal distance from the ambient wall.
-- source:
--   Lean project Theorems/RectangleTilingsShoulderedUpperPrimitives.lean, lines 86–339. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and contact geometry (lines 194–204).

import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_30.hex_27.Def_RectangleTilingsShoulderedUpperPrimitives
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_cc.hex_47.Def_RectangleTilingsPeriodicSourceWallSplit
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Literal upper primitives from the actual shouldered cohort. -/
set_option autoImplicit false
set_option maxHeartbeats 9500000
set_option maxRecDepth 14000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings





namespace ContinuousRectangleTilings.ProjectedArray.PhysicalCohortArrayPattern



end ContinuousRectangleTilings.ProjectedArray.PhysicalCohortArrayPattern

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_shoulderedUpperPrimitives_splitMargins_four {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (radius : ℤ) (hRadius : 0 < radius) :
    ∃ cutoff : ℕ, ∀ {τ : Type} [Fintype τ] (A : HalfOpenLatticeBox 3)
      (movie : Fin 4) (start : ℤ) (height reserve far bound transverse W : ℕ)
      (space : ℤ) (arena : Finset (Site 3)) (atom : τ → HalfOpenLatticeBox 3),
    let upper (q : τ) := paletteHalo (atom q) W
    let holes := Finset.univ.biUnion (fun q => (upper q).finsetCells)
    ∀ H : AuxiliaryBasePrimitiveCover M transverse bound (arena \ holes),
    arena ⊆ A.finsetCells →
    (∀ q, (upper q).finsetCells ⊆ arena) →
    (∀ q j, A.lower j + (reserve : ℤ) ≤ (upper q).lower j ∧
      (upper q).upper j + (reserve : ℤ) ≤ A.upper j) →
    (Pairwise fun p q => Disjoint (upper p).finsetCells (upper q).finsetCells) →
    (∀ q j, (cutoff : ℤ) ≤ (atom q).upper j - (atom q).lower j) →
    (∀ q j, 2 * radius + (M : ℤ) < (atom q).upper j - (atom q).lower j) →
    0 ≤ space → space + 2 * radius + (M : ℤ) < W → (cutoff : ℤ) ≤ W →
    (M : ℕ) ∣ W → cutoff ≤ height → 0 < transverse →
    2 * radius + (M : ℤ) + 1 ≤ transverse → 0 < reserve →
    reserve ≤ far →
    (∀ j, 2 * (far : ℤ) + 2 * ((max reserve far : ℕ) : ℤ) + (M : ℤ) ≤ A.upper j - A.lower j) →
    (∀ q j, (far : ℤ) ≤ (upper q).lower j - A.lower j ∨ (far : ℤ) ≤ A.upper j - (upper q).upper j) →
    (∀ p, (H.box p).NormalWallMargins A (H.normal p) reserve ∧
      (H.box p).NormalContactWidth A (H.normal p) reserve) →
    ∃ D : ShoulderedUpperPrimitives P M movie A start height reserve
        (2 * bound + 6 * Fintype.card τ) radius space arena atom,
      ∀ p : Fin D.count, let j := D.normal p
      (far : ℤ) ≤ (D.box p).lower j - A.lower j ∨ (far : ℤ) ≤ A.upper j - (D.box p).upper j := by sorry
