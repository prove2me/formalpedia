-- Prove2me | Definitions.hex_8e.hex_5b.Def_RectangleTilingsActualCompactSourceBounds
-- name    : RectangleTilingsActualCompactSourceBounds
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:56:04.96224+00:00
-- url     : https://prove2.me/theorems/8e5beba9-65ff-5511-9cba-022c2c84e4b5
-- title:
--   RectangleTilingsActualCompactSourceBounds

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
import Definitions.hex_1a.hex_4b.Def_RectangleTilingsActualRunPaletteCapacity
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_aa.hex_26.Def_RectangleTilingsProtectedPositiveUnion
import Definitions.hex_8b.hex_55.Def_RectangleTilingsActualGlobalPositiveUnion
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_b2.hex_c6.Def_RectangleTilingsActualAtomicStrata
import Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition

/-!
# Canonical source bounds for compact components and their correction packets

The finite compact work-box bound is selected before the regulated scale.
Its components stay within two scales of the original core corner and five
scales of the genuine owner anchor used by the incoming request code.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical











theorem actualEndpointLevels_mono_radius {d nearFactor gap A B : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (anchor : Site d)
    (hAB : A ≤ B) (i : Fin d) : actualEndpointLevels F x A anchor i ⊆ actualEndpointLevels F x B anchor i := by
  intro a ha
  obtain ⟨C, hC, he⟩ := (mem_actualEndpointLevels F x A anchor i a).mp ha
  obtain ⟨u, hu, hnear⟩ := nearbyAssignedBoxes_site_witness F x A anchor hC
  exact (mem_actualEndpointLevels F x B anchor i a).mpr
    ⟨C, hu ▸ nearbyAssignedBoxes_mem F x B anchor u (hnear.mono (Nat.mul_le_mul_right _ hAB)), he⟩

def ActualProtectedPositivePacket.enlarge_neighborhood
    {nearFactor gap A A' R R' extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {anchor : Site 4} {kind : CoreRodPaletteKind}
    (T : ActualProtectedPositivePacket F x P A R extent pitch clearance anchor slot kind)
    (hA : A ≤ A') (hR : R ≤ R') :
    ActualProtectedPositivePacket F x P A' R' extent pitch clearance anchor slot kind where
  center := T.center
  packet := T.packet
  levels i := actualEndpointLevels_mono_radius F x anchor hA i (T.levels i)
  near k z hz := (T.near k z hz).mono (Nat.mul_le_mul_right _ hR)

def ActualProtectedPositivePacket.enlarge_extent
    {nearFactor gap A R extent extent' pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {anchor : Site 4} {kind : CoreRodPaletteKind}
    (T : ActualProtectedPositivePacket F x P A R extent pitch clearance anchor slot kind)
    (he : extent ≤ extent') :
    ActualProtectedPositivePacket F x P A R extent' pitch clearance anchor slot kind where
  center := T.center
  packet := T.packet.enlarge_extent (by exact_mod_cast he)
  levels := T.levels
  near := T.near



end ContinuousRectangleTilings


