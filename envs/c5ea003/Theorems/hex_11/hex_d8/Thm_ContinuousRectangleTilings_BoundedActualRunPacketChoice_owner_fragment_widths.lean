-- Prove2me | Theorems.hex_11.hex_d8.Thm_ContinuousRectangleTilings_BoundedActualRunPacketChoice_owner_fragment_widths
-- name    : ContinuousRectangleTilings.BoundedActualRunPacketChoice.owner_fragment_widths
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T05:06:52.438499+00:00
-- url     : https://prove2.me/theorems/11d82c3c-7ffe-5e3a-b794-b82973c9f7ef
-- title:
--   Width bounds for the owner fragments of a run packet
-- statement:
--   For the literal intersection of a selected four-dimensional run box with any coarse owner that it meets, every side is at least the positive lower bound $g_0$. Each transverse side is at most twice the packet extent, and the run side has exactly the prescribed full length.
-- source:
--   Lean project Theorems/RectangleTilingsRunFragmentGeometry.lean, lines 65–136.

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
import Definitions.hex_65.hex_f2.Def_RectangleTilingsDirectionalModuli
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_aa.hex_26.Def_RectangleTilingsProtectedPositiveUnion
import Definitions.hex_8a.hex_d1.Def_RectangleTilingsCoherentRunCompression
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_8b.hex_55.Def_RectangleTilingsActualGlobalPositiveUnion
import Definitions.hex_8f.hex_e6.Def_RectangleTilingsActualCompactPositiveFamilies
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Literal owner intersections of placed face-run packets

A packet box meets only its two actual face owners. Its designated run
interval is unchanged in either owner. The face depth and transverse
width metadata give the fixed physical minimum in every nonempty fragment.
-/

set_option autoImplicit false
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped Classical

theorem ContinuousRectangleTilings.BoundedActualRunPacketChoice.owner_fragment_widths
    {nearFactor gap minimum extent pitch clearance slot K g0 : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {anchor : Site 4} {run : Fin 4} {start finish : ℤ} {D E : HalfOpenLatticeBox 4}
    {active : Prop} {vector : HalfOpenLatticeBox 4 → RectangleChargeRing P}
    (C : BoundedActualRunPacketChoice F x P minimum extent pitch clearance anchor slot run start finish D E active vector K)
    (hD : ∃ u, F.boxAt x u = D) (hE : ∃ u, F.boxAt x u = E)
    (hg0 : 0 < g0) (hmin : g0 ≤ minimum) (hlong : (g0 : ℤ) ≤ finish - start)
    (k : Fin C.packet.packet.count) (owner : Site 4)
    (hne : ∃ z, z ∈ (C.packet.packet.box k).cells ∧ z ∈ (F.boxAt x owner).cells) :
    (∀ i, (g0 : ℤ) ≤
      (literalBoxIntersection (C.packet.packet.box k) (F.boxAt x owner)).upper i -
        (literalBoxIntersection (C.packet.packet.box k) (F.boxAt x owner)).lower i) ∧
    (∀ i ≠ run, (literalBoxIntersection (C.packet.packet.box k) (F.boxAt x owner)).upper i -
        (literalBoxIntersection (C.packet.packet.box k) (F.boxAt x owner)).lower i ≤ 2 * (extent : ℤ)) ∧
    (literalBoxIntersection (C.packet.packet.box k) (F.boxAt x owner)).upper run -
      (literalBoxIntersection (C.packet.packet.box k) (F.boxAt x owner)).lower run = finish - start := by sorry
