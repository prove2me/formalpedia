-- Prove2me | Theorems.hex_b8.hex_6c.Thm_ContinuousRectangleTilings_BoundedActualRunPacketChoice_directional_fragment_of_normal_padding
-- name    : ContinuousRectangleTilings.BoundedActualRunPacketChoice.directional_fragment_of_normal_padding
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T05:18:01.056485+00:00
-- url     : https://prove2.me/theorems/b86c7990-1d50-5bb9-b201-ca359261bc1f
-- title:
--   Directional geometry of an original routed run fragment
-- statement:
--   A nonempty intersection of a protected run packet box with an actual owner box is an admissible directional hole under the stated normal padding and routing budgets. The theorem covers both the case where the run axis is the movie axis and the case where it is a base axis.
-- source:
--   Lean project Theorems/RectangleTilingsOriginalRunDirectionalHoles.lean, lines 55–133. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Definitions.hex_2c.hex_d8.Def_RectangleTilingsActualJointPrivateSlots
import Definitions.hex_b1.hex_30.Def_RectangleTilingsTerminalRunFragments
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_aa.hex_26.Def_RectangleTilingsProtectedPositiveUnion
import Definitions.hex_01.hex_e2.Def_RectangleTilingsProtectedPalettes
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_8a.hex_d1.Def_RectangleTilingsCoherentRunCompression
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_8b.hex_55.Def_RectangleTilingsActualGlobalPositiveUnion
import Definitions.hex_52.hex_cd.Def_RectangleTilingsActualGlobalPaletteSeparation
import Definitions.hex_8f.hex_e6.Def_RectangleTilingsActualCompactPositiveFamilies
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Directional holes for the original literal class runs

The lower normal endpoint is the bounded core's upper endpoint and the
upper normal endpoint is the assembled class endpoint. Actual source
padding therefore protects both. A positive protected face packet with
those literal endpoints inherits the complete directional hole predicate.
-/

set_option autoImplicit false
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped Classical

theorem ContinuousRectangleTilings.BoundedActualRunPacketChoice.directional_fragment_of_normal_padding
    {nearFactor gap minimum extent pitch clearance slot K slots terminal g0 B0 G : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {anchor : Site 4} {run : Fin 4} {start finish : ℤ} {D E : HalfOpenLatticeBox 4}
    {active : Prop} {vector : HalfOpenLatticeBox 4 → RectangleChargeRing P}
    (C : BoundedActualRunPacketChoice F x P minimum extent pitch clearance anchor slot run start finish D E active vector K)
    (hD : ∃ u, F.boxAt x u = D) (hE : ∃ u, F.boxAt x u = E)
    (movie : Fin 4) (hg0 : 0 < g0) (hmin : g0 ≤ minimum)
    (hlong : (g0 : ℤ) ≤ finish - start) (hterminal : (terminal : ℤ) ∣ finish - start)
    (hpD : EndpointBoundaryPadded (D.lower run) (D.upper run) (g0 : ℤ) start ∧
      EndpointBoundaryPadded (D.lower run) (D.upper run) (g0 : ℤ) finish)
    (hpE : EndpointBoundaryPadded (E.lower run) (E.upper run) (g0 : ℤ) start ∧
      EndpointBoundaryPadded (E.lower run) (E.upper run) (g0 : ℤ) finish)
    (hB0 : 2 * extent ≤ B0) (hs : slot < slots) (hfactor : 18 ≤ nearFactor)
    (hG : g0 ≤ G) (hclear : G ≤ clearance) (hcut : extent + G ≤ gap)
    (hbudget : paletteTubeRadius slots pitch clearance + G ≤ gap)
    (k : Fin C.packet.packet.count) (owner : Site 4)
    (hne : ∃ z, z ∈ (C.packet.packet.box k).cells ∧ z ∈ (F.boxAt x owner).cells) :
    DirectionalHoleAdmissible (F.boxAt x owner)
      (literalBoxIntersection (C.packet.packet.box k) (F.boxAt x owner)) movie terminal g0 B0 G
      (literalRunHoleKind movie run) := by sorry
