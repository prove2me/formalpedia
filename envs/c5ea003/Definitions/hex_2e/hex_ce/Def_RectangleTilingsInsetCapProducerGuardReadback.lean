-- Prove2me | Definitions.hex_2e.hex_ce.Def_RectangleTilingsInsetCapProducerGuardReadback
-- name    : RectangleTilingsInsetCapProducerGuardReadback
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:35:30.276475+00:00
-- url     : https://prove2.me/theorems/2ecef5cf-799e-59b2-b455-06e45b0fc4aa
-- title:
--   RectangleTilingsInsetCapProducerGuardReadback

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
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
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
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_3d.hex_ef.Def_RectangleTilingsCapRelayNeighborhoods
import Definitions.hex_0d.hex_1a.Def_RectangleTilingsLiteralCapCornerCatalogue
import Definitions.hex_12.hex_cd.Def_RectangleTilingsInsetLiteralCapPartition
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_81.hex_4b.Def_RectangleTilingsLiteralProducerCatalogue
import Definitions.hex_49.hex_1a.Def_RectangleTilingsInsetPhaseCapGrid
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Read the literal cap partition's corner geometry and active-clear
field directly into the native/cap guard package, including empty caps. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours
open scoped Classical

variable {ι : Type} {P : Finset (Box 3)} {A : HalfOpenLatticeBox 3} {B : HalfOpenLatticeBox 2}
  {I : Finset ι} {R : ι → HalfOpenLatticeBox 3} {phase : Site 2} {mesh : ℕ}
  {cut : ℤ} {capHeight : ℕ} {upper : Bool}

def InsetLiteralCapPartition.cornerProducer
    (S : InsetLiteralCapPartition P (tailLatticeBox A) B I R phase mesh cut capHeight upper)
    (C : ↥S.corners) (q : Site 2) (z : ℤ) (height wide lead margin : ℕ)
    (hMesh : 0 < mesh) (hWide : 0 < wide) (hB : B.IsNestedIn (tailLatticeBox A))
    (hMargin : 3 * mesh ≤ margin)
    (hQ : ∀ j, B.lower j + (margin : ℤ) ≤ q j ∧ q j + (wide : ℤ) + margin ≤ B.upper j) :
    LiteralProducer (tailLatticeBox A) :=
  literalCapCornerProducer (tailLatticeBox A) B C.val q cut z mesh height wide lead margin upper hMesh hWide hB
    (fun j => sub_pos.mp ((Int.natCast_pos.mpr hMesh).trans_le ((S.corner_data C.val C.property).2.1 j).2.1))
    (S.corner_data C.val C.property).2.2
    (fun j => ((S.corner_data C.val C.property).2.1 j).1)
    (fun j => ((S.corner_data C.val C.property).2.1 j).2.2) hMargin hQ







end ContinuousRectangleTilings


