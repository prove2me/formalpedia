-- Prove2me | Theorems.hex_b1.hex_cf.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_shoulderedLiteralCohortCompiler_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_shoulderedLiteralCohortCompiler_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:11:10.307486+00:00
-- url     : https://prove2.me/theorems/b1cfa695-80a6-52d2-93a6-de0864533fa0
-- title:
--   Positive literal cohort compilation with array shoulders
-- statement:
--   For disjoint cohort arenas with prescribed cuts, compile positive cohort stages and simultaneous upper ports. The port normal axis and span come from their actual primitive pieces, and outgoing ports have the required pair separation and clearance from the array footprints in their own cohort.
-- source:
--   Lean project Theorems/RectangleTilingsShoulderedLiteralCohortCompiler.lean, lines 14–229. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_d3.hex_17.Def_RectangleTilingsWallCompiledLiteralCohorts
import Definitions.hex_30.hex_27.Def_RectangleTilingsShoulderedUpperPrimitives
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_6a.hex_5c.Def_RectangleTilingsLiteralCohortArrayStage
import Definitions.hex_85.hex_cb.Def_RectangleTilingsGroupedArrayConverters
import Definitions.hex_93.hex_4d.Def_RectangleTilingsFixedWindowExportSelectors
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Emit every native and shoulder primitive on one common literal face. -/
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 16000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open ProjectedArray

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_shoulderedLiteralCohortCompiler_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (width : ℕ) (hW : 0 < width) (retile : PrimitiveWindowRetiler P M width)
    (guard : ℤ) (hGuard : 0 ≤ guard) :
    ∃ (lower : ℕ) (radius : ℤ), 0 < lower ∧ 0 < radius ∧
    let upper := 2 * width + (M : ℕ)
    ∀ {κ : Type} [Fintype κ] (B : HalfOpenLatticeBox 3) (buffer : ℕ) (start : ℤ) (height scale bound : ℕ)
      (space : ℤ) (cut : κ → ℤ) (input core : κ → Finset (Site 3))
      (count : κ → ℕ) (a : ∀ c, Fin (count c) → Atom P),
    let top := start + (height : ℤ)
    let arena (c : κ) := input c ∪ core c
    let arrays (c : κ) := arrayRowBase movie scale (a c)
    let atom (c : κ) (p : Fin (count c)) := arrayFootprint movie (a c p) scale
    (∀ c, start + (lower : ℤ) ≤ cut c ∧ cut c + (upper : ℤ) ≤ top) →
    (Pairwise fun c d => Disjoint (arena c) (arena d)) → (∀ c, Disjoint (input c) (core c)) →
    (∀ c, arrays c ⊆ arena c) → (∀ c j, (a c j).height = (cut c - start).toNat) →
    (∀ c, Pairwise fun j k => Disjoint (atom c j).finsetCells (atom c k).finsetCells) →
    (∀ c, CohortCoreCover M lower (core c)) →
    ∀ C : ∀ c, ShoulderedUpperPrimitives P M movie B (cut c) (top - cut c).toNat buffer bound radius space (arena c) (atom c),
    ∃ X : ∀ c, LiteralCohortStageCertificate P M movie scale (width + M) bound start (cut c) height
      (arena c) (input c) (a c),
      (∀ c p j, j ≠ (X c).streams.normal p →
        (width : ℤ) ≤ ((X c).streams.box p).upper j - ((X c).streams.box p).lower j) ∧
      (∀ c p, EventStreamProtection B movie ((X c).streams.box p) ((X c).streams.normal p) buffer guard) ∧
      (Pairwise fun p q : Σ c, Fin (X c).streams.count =>
        ((X p.1).streams.footprint p.2).SeparatedBy ((X q.1).streams.footprint q.2) guard) ∧
      (∀ c p q, ((X c).streams.footprint p).SeparatedBy (atom c q) space) ∧
      ∃ source : ∀ c, Fin (X c).streams.count → Fin (C c).count,
        ∀ c p,
          let j := (C c).normal (source c p)
          let Q := ((X c).streams.box p)
          (X c).streams.normal p = movie.succAbove j ∧
          Q.lower (movie.succAbove j) = ((C c).box (source c p)).lower j ∧
          Q.upper (movie.succAbove j) = ((C c).box (source c p)).upper j := by sorry
