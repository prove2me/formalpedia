-- Prove2me | Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
-- name    : RectangleTilingsDirectionalFillerInterface
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:59:55.490481+00:00
-- url     : https://prove2.me/theorems/169ef6d0-0f93-51bc-b870-15340cdef74c
-- title:
--   RectangleTilingsDirectionalFillerInterface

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
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_9f.hex_59.Def_RectangleTilingsOwnerCatalogueMacroCurrent
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry

/-!
# Exact directional four-dimensional filler and global assembly interface

This is the restricted statement in the archived directional-filler note.
The designated run class is retained even when its normal interval is
bounded. The local minimum precedes hole count and bounded side catalogue;
separation and ambient threshold may depend on those finite bounds.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Topology Classical

inductive DirectionalHoleKind (movie : Fin 4) where
  | bounded
  | movieLong
  | baseRun (axis : Fin 4) (transverse : axis ≠ movie)

def DirectionalHoleKind.requiredGap {movie : Fin 4} (kind : DirectionalHoleKind movie)
    (g0 G : ℕ) (axis : Fin 4) : ℕ :=
  if axis = movie then g0 else
    match kind with
    | .bounded => G
    | .movieLong => G
    | .baseRun normal _ => if axis = normal then g0 else G

def DirectionalHoleKind.sideCondition {movie : Fin 4} (kind : DirectionalHoleKind movie)
    (M B0 : ℕ) (B : HalfOpenLatticeBox 4) : Prop :=
  match kind with
  | .bounded => ∀ i, B.upper i - B.lower i ≤ (B0 : ℤ)
  | .movieLong => ∀ i ≠ movie, B.upper i - B.lower i ≤ (B0 : ℤ)
  | .baseRun normal _ =>
      ((M : ℤ) ∣ B.upper normal - B.lower normal) ∧
        ∀ i ≠ normal, B.upper i - B.lower i ≤ (B0 : ℤ)

structure DirectionalHoleAdmissible (ambient B : HalfOpenLatticeBox 4)
    (movie : Fin 4) (M g0 B0 G : ℕ) (kind : DirectionalHoleKind movie) : Prop where
  nested : B.IsNestedIn ambient
  minimum_width : ∀ i, (g0 : ℤ) ≤ B.upper i - B.lower i
  side_condition : kind.sideCondition M B0 B
  boundary_gaps : ∀ i,
    (B.lower i = ambient.lower i ∨ (kind.requiredGap g0 G i : ℤ) ≤ B.lower i - ambient.lower i) ∧
    (B.upper i = ambient.upper i ∨ (kind.requiredGap g0 G i : ℤ) ≤ ambient.upper i - B.upper i)

/-- The local conclusion is positive tiling of the original literal
punctured box. Hole indices are a subset of `Fin K`, retaining multiplicity. -/
def DirectionalFillerAt (P : Finset (Box 4)) (M : ℕ) (movie : Fin 4)
    (g0 K B0 G L : ℕ) : Prop :=
  ∀ (ambient : HalfOpenLatticeBox 4) (holes : Finset (Fin K))
    (box : Fin K → HalfOpenLatticeBox 4) (kind : Fin K → DirectionalHoleKind movie),
    (∀ i, (L : ℤ) ≤ ambient.upper i - ambient.lower i) →
    (∀ h ∈ holes, DirectionalHoleAdmissible ambient (box h) movie M g0 B0 G (kind h)) →
    ((holes : Set (Fin K)).Pairwise (fun h k => (box h).SeparatedBy (box k) (G : ℤ))) →
    finiteRegionCharge P (ambient.finsetCells \ holes.biUnion (fun h => (box h).finsetCells)) = 0 →
    FiniteRegionTiling P (ambient.finsetCells \ holes.biUnion (fun h => (box h).finsetCells))

/-- The quantifier order fixes the physical minimum before packet count
and bounded widths. Only separation and ambient size depend on them. -/
def HasUniformDirectionalFiller (P : Finset (Box 4)) (M : ℕ) (movie : Fin 4) : Prop :=
  ∃ g0 : ℕ, 0 < g0 ∧ ∀ K B0 : ℕ, g0 ≤ B0 →
    ∃ G L : ℕ, g0 ≤ G ∧ 0 < L ∧ DirectionalFillerAt P M movie g0 K B0 G L

/-- Geometry and exact zero charge of a particular literal residual,
before applying any local filling theorem. -/
structure DirectionalResidualCertificate (P : Finset (Box 4)) (M : ℕ) (movie : Fin 4)
    (g0 K B0 G : ℕ) (ambient : HalfOpenLatticeBox 4) (residual : Finset (Site 4)) where
  holes : Finset (Fin K)
  box : Fin K → HalfOpenLatticeBox 4
  kind : Fin K → DirectionalHoleKind movie
  admissible : ∀ h ∈ holes, DirectionalHoleAdmissible ambient (box h) movie M g0 B0 G (kind h)
  separated : (holes : Set (Fin K)).Pairwise (fun h k => (box h).SeparatedBy (box k) (G : ℤ))
  literal_residual : residual = ambient.finsetCells \ holes.biUnion (fun h => (box h).finsetCells)
  charge_zero : finiteRegionCharge P residual = 0





end ContinuousRectangleTilings


