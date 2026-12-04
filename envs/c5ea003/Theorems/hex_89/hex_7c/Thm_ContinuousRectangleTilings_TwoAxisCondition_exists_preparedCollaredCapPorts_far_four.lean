-- Prove2me | Theorems.hex_89.hex_7c.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_preparedCollaredCapPorts_far_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_preparedCollaredCapPorts_far_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T10:47:30.221821+00:00
-- url     : https://prove2.me/theorems/897c1d78-b8d8-5a40-bafb-728c8f9b754f
-- title:
--   Prepared cap ports with independent far clearance
-- statement:
--   Given a literal auxiliary cap core, nested collar primitives and their selected baselines, emit a positive bounded family of upper ports. The ports satisfy a common early aperture, pair guard, clearance from physical stock and a separate far clearance from at least one normal wall. No-outlet collars remain protected in their full outer enclosures.
-- source:
--   Lean project Theorems/RectangleTilingsPreparedCollaredCapPorts.lean, lines 15–178. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_30.hex_e5.Def_RectangleTilingsOuterCapEndpointArrays
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_73.hex_32.Def_RectangleTilingsChartAuxiliaryCover
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Literal outlets of the prepared cap chart, including protected
array footprints among the actual collar interiors. -/

set_option autoImplicit false
set_option maxHeartbeats 9900000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_preparedCollaredCapPorts_far_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ V ∈ P, ∀ j, (V j : ℕ) ∣ (M : ℕ)) (floor : ℕ) :
    ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ minimum : ℕ, ∃ radius : ℤ, 0 < radius ∧
    ∀ {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3) (E F : ι → HalfOpenLatticeBox 3)
      (movie : Fin 4) (start : ℤ) (height width limit count pad : ℕ) (space : ℤ) (far : ℕ),
    let core := B.finsetCells \ I.biUnion (fun p => (E p).finsetCells)
    let physical := I.biUnion (fun p => (F p).finsetCells)
    ∀ (H : AuxiliaryBasePrimitiveCover M width limit core)
      (baseline : Fin H.count → Site 3)
      (S : ∀ p : ↥I, CapCollarPrimitives P M movie start height radius space (E p.val) (F p.val)),
    let slots := Σ p : ↥I, Fin (S p).count
    let keys := Fin H.count ⊕ slots
    let own : keys → Fin 3 := Sum.elim H.normal (fun p => (S p.1).normal p.2)
    let box : keys → HalfOpenLatticeBox 3 := Sum.elim H.box (fun p => (S p.1).box p.2)
    I.card ≤ count → minimum ≤ height →
    (∀ p ∈ I, (F p).IsNestedIn (E p) ∧ (E p).IsNestedIn B ∧ ∀ j, (E p).lower j < (E p).upper j) →
    ((I : Set ι).PairwiseDisjoint fun p => (E p).finsetCells) →
    (∀ p, ∀ j ≠ H.normal p, (H.box p).lower j + radius ≤ baseline p j ∧
      baseline p j + radius < (H.box p).upper j ∧ (M : ℤ) ∣ baseline p j - (H.box p).lower j) →
    (∀ p ∈ I, ∀ Q : HalfOpenLatticeBox 3, Q.IsNestedIn B → (∀ j, Q.lower j < Q.upper j) →
      Q.SeparatedBy (E p) 0 → Q.SeparatedBy (F p) space) →
    (∀ p : keys, let j := own p
      (pad : ℤ) ≤ (box p).upper j - (box p).lower j ∧
      ((box p).lower j = B.lower j ∨ (pad : ℤ) ≤ (box p).lower j - B.lower j) ∧
      ((box p).upper j = B.upper j ∨ (pad : ℤ) ≤ B.upper j - (box p).upper j) ∧
      ((far : ℤ) ≤ (box p).lower j - B.lower j ∨ (far : ℤ) ≤ B.upper j - (box p).upper j)) →
    ∃ U : Finset (Site 4), ∃ ports : LiteralMoviePorts M movie (start + (height : ℤ)) (C + (M : ℕ))
      (limit + 6 * count) true U,
    let body := extrudedRegion movie start height (B.finsetCells \ physical)
    (0 < H.count → 0 < ports.count) ∧
    (∀ p j, j ≠ ports.normal p → (C : ℤ) ≤ (ports.box p).upper j - (ports.box p).lower j) ∧
    Pairwise (fun p q => (ports.footprint p).SeparatedBy (ports.footprint q) guard) ∧
    (∀ p q, q ∈ I → (ports.footprint p).SeparatedBy (F q) space) ∧
    (∀ p (q : ↥I), (S q).count = 0 → (ports.footprint p).SeparatedBy (E q.val) 0) ∧
    (∀ p j, movie.succAbove j ≠ ports.normal p →
      B.lower j + guard ≤ (ports.footprint p).lower j ∧ (ports.footprint p).upper j + guard ≤ B.upper j) ∧
    (∀ p j, movie.succAbove j = ports.normal p →
      (pad : ℤ) ≤ (ports.footprint p).upper j - (ports.footprint p).lower j ∧
      ((ports.footprint p).lower j = B.lower j ∨ (pad : ℤ) ≤ (ports.footprint p).lower j - B.lower j) ∧
      ((ports.footprint p).upper j = B.upper j ∨ (pad : ℤ) ≤ B.upper j - (ports.footprint p).upper j) ∧
      ((far : ℤ) ≤ (ports.footprint p).lower j - B.lower j ∨ (far : ℤ) ≤ B.upper j - (ports.footprint p).upper j)) ∧
    U ⊆ body ∧ FiniteRegionTiling P (body \ U) := by sorry
