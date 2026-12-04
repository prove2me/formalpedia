-- Prove2me | Theorems.hex_47.hex_6e.Thm_ContinuousRectangleTilings_PrivateWrapper_exists_boundary_backbone
-- name    : ContinuousRectangleTilings.PrivateWrapper.exists_boundary_backbone
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T07:59:10.167725+00:00
-- url     : https://prove2.me/theorems/476ed872-012c-5ccf-8335-97fabdde0a1d
-- title:
--   A boundary line clear of the private wrapper arena
-- statement:
--   In a sufficiently tall projected base, the private wrapper arena leaves a point on the designated lower boundary whose entire movie line avoids the arena. The room requirement depends on the number and bounded projected widths of the wrapper obstacles.
-- source:
--   Lean project Theorems/RectangleTilingsCollectorBoundaryBackbone.lean, lines 14–88. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192).

import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_de.hex_18.Def_RectangleTilingsPrivateWrapper
import Definitions.hex_fd.hex_27.Def_RectangleTilingsPrivateColumnExterior
import Definitions.hex_b1.hex_bf.Def_RectangleTilingsTerminalEscapeExterior
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_6c.hex_b6.Def_RectangleTilingsPrismConnectivity
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The private collector has an unused point on the literal lower
lateral face, uniformly at every normal height. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

section
namespace ContinuousRectangleTilings.PrivateWrapper
end ContinuousRectangleTilings.PrivateWrapper
open ContinuousRectangleTilings
open ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes SparseDetours

theorem ContinuousRectangleTilings.PrivateWrapper.exists_boundary_backbone {κ : Type} [Fintype κ]
    (a N bound : ℕ) (B : HalfOpenLatticeBox 2) (T : κ → HalfOpenLatticeBox 2)
    (q : κ → Site 2) (y start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right s : ℤ)
    (hN : Fintype.card κ ≤ N) (ha : a ≤ bound)
    (hHull : ∀ i, (hull a (T i) (q i) (y i)).upper 1 -
      (hull a (T i) (q i) (y i)).lower 1 ≤ (bound : ℤ))
    (hOrdered : ∀ i j, (T i).lower j ≤ (T i).upper j)
    (hSourceX : ∀ i, (T i).upper 0 ≤ q i 0 ∨ q i 0 + (a : ℤ) ≤ (T i).lower 0)
    (hBase : B.lower 0 < B.upper 0)
    (hColumns : ∀ i, B.lower 0 < q i 0) (hLeft : B.lower 0 < left)
    (hRoom : 2 * reach (N + 1) 1 bound 1 0 + 1 ≤ B.upper 1 - B.lower 1) :
    ∃ p ∈ B.cells, p 0 = B.lower 0 ∧
      ∀ z : ℤ, liftSite z p ∉ arena a T q y start height level length left right s := by sorry
