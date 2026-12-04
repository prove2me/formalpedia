-- Prove2me | Theorems.hex_34.hex_10.Thm_ContinuousRectangleTilings_AuxiliaryBasePrimitiveCover_exists_rosteredCapCoreWithCollars
-- name    : ContinuousRectangleTilings.AuxiliaryBasePrimitiveCover.exists_rosteredCapCoreWithCollars
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T08:58:02.925044+00:00
-- url     : https://prove2.me/theorems/34102fc9-e67e-5dd4-a4ac-d557c554658c
-- title:
--   Positive cap core with rostered collar outlets
-- statement:
--   Compile a wide auxiliary cap core together with already emitted collar outlets using a common aperture. The result is the literal indexed union of core and collar outlets with the required late separation, plus a positive tiling of their joint domain outside precisely those outlets.
-- source:
--   Lean project Theorems/RectangleTilingsRosteredPositiveCapCore.lean, lines 67–210. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Definitions.hex_12.hex_1f.Def_RectangleTilingsRosteredPositiveCapCore
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Positive early-width cap outlets with a later-selected spatial gap.
The catalogue keeps the actual core and collar keys. -/

set_option autoImplicit false
set_option maxHeartbeats 9000000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

theorem ContinuousRectangleTilings.AuxiliaryBasePrimitiveCover.exists_rosteredCapCoreWithCollars
    {P : Finset (Box 4)} {M : ℕ+} {C minimum bound : ℕ} {V : Finset (Site 3)}
    (H : AuxiliaryBasePrimitiveCover M minimum bound V)
    (emit : PrimitiveCapOutletEmitter P M C) (hC : 0 < C)
    (movie : Fin 4) (start : ℤ) (height late budget : ℕ)
    {ι : Type} [Fintype ι] (F : Finset (Site 4))
    (R : ι → HalfOpenLatticeBox 4) (normal : ι → Fin 3)
    (hHeight : 2 * C + (M : ℕ) ≤ height) (hCount : Fintype.card ι + bound ≤ budget)
    (hWide : ∀ p j, j ≠ H.normal p →
      (((2 * max C late + 2 * C + (M : ℕ)) +
        endpointAvoidanceWidth budget M (late + C + (M : ℕ)) : ℕ) : ℤ) ≤
          (H.box p).upper j - (H.box p).lower j)
    (hPeriod : ∀ p, (M : ℤ) ∣ (R p).upper (movie.succAbove (normal p)) - (R p).lower (movie.succAbove (normal p)))
    (hPos : ∀ p, (R p).lower (movie.succAbove (normal p)) < (R p).upper (movie.succAbove (normal p)))
    (hWidth : ∀ p j, j ≠ movie.succAbove (normal p) →
      (C : ℤ) ≤ (R p).upper j - (R p).lower j ∧ (R p).upper j - (R p).lower j < (C : ℤ) + (M : ℤ))
    (hTime : ∀ p, (R p).upper movie = start + (height : ℤ))
    (hSep : Pairwise fun p q => (projectedLatticeBox (R p) movie).SeparatedBy
      (projectedLatticeBox (R q) movie) (late : ℤ))
    (hSub : Finset.univ.biUnion (fun p => (R p).finsetCells) ⊆ F)
    (hTile : FiniteRegionTiling P (F \ Finset.univ.biUnion (fun p => (R p).finsetCells)))
    (hDis : Disjoint (extrudedRegion movie start height V) F) :
    ∃ Q : Fin H.count → HalfOpenLatticeBox 4,
    ∃ source : Finset (Site 4),
    ∃ T : LiteralMoviePorts M movie (start + (height : ℤ)) (C + (M : ℕ)) budget true source,
      let key := Fin H.count ⊕ ι
      let raw : key → HalfOpenLatticeBox 4 := Sum.elim Q R
      let axis : key → Fin 3 := Sum.elim H.normal normal
      source = Finset.univ.biUnion (fun p : key => (raw p).finsetCells) ∧
      (∀ p, let j := H.normal p
        (Q p).lower (movie.succAbove j) = (H.box p).lower j ∧
        (Q p).upper (movie.succAbove j) = (H.box p).upper j) ∧
      (∀ p, (Q p).finsetCells ⊆ extrudedRegion movie start height (H.box p).finsetCells) ∧
      (∀ p j, j ≠ H.normal p →
        (H.box p).lower j + (late : ℤ) ≤ (Q p).lower (movie.succAbove j) ∧
        (Q p).upper (movie.succAbove j) + (late : ℤ) ≤ (H.box p).upper j) ∧
      (∀ p j, j ≠ T.normal p → (C : ℤ) ≤ (T.box p).upper j - (T.box p).lower j) ∧
      Pairwise (fun p q => (T.footprint p).SeparatedBy (T.footprint q) (late : ℤ)) ∧
      (∃ e : Fin T.count ≃ key, ∀ p, T.box p = raw (e p) ∧ T.normal p = movie.succAbove (axis (e p))) ∧
      source ⊆ extrudedRegion movie start height V ∪ F ∧
      FiniteRegionTiling P ((extrudedRegion movie start height V ∪ F) \ source) := by sorry
