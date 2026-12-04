-- Prove2me | Theorems.hex_84.hex_0c.Thm_ContinuousRectangleTilings_exists_directionalResidualCertificate_of_balanced_holes
-- name    : ContinuousRectangleTilings.exists_directionalResidualCertificate_of_balanced_holes
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T05:07:53.625646+00:00
-- url     : https://prove2.me/theorems/840cce89-b229-5cd2-8811-e27ecb241f73
-- title:
--   A directional residual certificate from balanced holes
-- statement:
--   A finite separated family of admissible holes with size at most the prescribed count and total charge equal to the ambient box's charge gives a directional residual certificate for exactly the complement of the original holes.
-- source:
--   Lean project Theorems/RectangleTilingsFiniteDirectionalResiduals.lean, lines 18–88. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, charge and periodic cancellation (lines 141–167).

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
import Definitions.hex_16.hex_99.Def_RectangleTilingsPaletteBoundaryGaps
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Finite labelled directional residual certificates

Real carrier labels are injected into a fixed `Fin K` without changing
any literal hole, designated kind or residual site. The checked sum of
owner-fragment charges gives exactly zero residual charge.
-/

set_option autoImplicit false
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped BigOperators Classical

theorem ContinuousRectangleTilings.exists_directionalResidualCertificate_of_balanced_holes
    (P : Finset (Box 4)) (M : ℕ) (movie : Fin 4) (g0 K B0 G : ℕ)
    (ambient : HalfOpenLatticeBox 4) {ι : Type*} (S : Finset ι)
    (box : ι → HalfOpenLatticeBox 4) (kind : ι → DirectionalHoleKind movie)
    (hcard : S.card ≤ K)
    (hadmissible : ∀ j ∈ S, DirectionalHoleAdmissible ambient (box j) movie M g0 B0 G (kind j))
    (hsep : (S : Set ι).Pairwise fun j k => (box j).SeparatedBy (box k) (G : ℤ))
    (hbalance : (∑ j ∈ S, finiteRegionCharge P (box j).finsetCells) = finiteRegionCharge P ambient.finsetCells) :
    Nonempty (DirectionalResidualCertificate P M movie g0 K B0 G ambient
      (ambient.finsetCells \ S.biUnion (fun j => (box j).finsetCells))) := by sorry
