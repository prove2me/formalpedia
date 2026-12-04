-- Prove2me | Definitions.hex_2d.hex_e9.Def_RectangleTilingsCoherentPositivePaletteSelection
-- name    : RectangleTilingsCoherentPositivePaletteSelection
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:56:46.765468+00:00
-- url     : https://prove2.me/theorems/2de9ebdf-3ef2-5893-be13-afb8a552b47a
-- title:
--   RectangleTilingsCoherentPositivePaletteSelection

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
import Definitions.hex_8e.hex_5b.Def_RectangleTilingsActualCompactSourceBounds
import Definitions.hex_8b.hex_b7.Def_RectangleTilingsRunMetadataTransport
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

/-!
# Coherent selection of positive palette certificates

Matching finite actual charts preserve both normalized endpoint incidence
and the entire normalized owner vector of every bounded relative region.
Thus pointwise physical positive certificates can be selected continuously
and equivariantly, without an assumed validity-congruence premise.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

structure RelativePositiveRegion (P : Finset (Box 4)) (window : ℕ) where
  region : Finset (Site 4)
  bound : ∀ z ∈ region, z ∈ latticeCube 4 window
  tiling : FiniteRegionTiling P region

def RelativePositiveRegion.atAnchor {P : Finset (Box 4)} {window : ℕ}
    (U : RelativePositiveRegion P window) (anchor : Site 4) : Finset (Site 4) :=
  U.region.image (fun z => anchor + z)

def RelativePositiveRegion.normalizedVector {nearFactor gap window : ℕ}
    {P : Finset (Box 4)} (U : RelativePositiveRegion P window)
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (anchor : Site 4)
    (relativeOwner : HalfOpenLatticeBox 4) : RectangleChargeRing P :=
  normalizedActualCarrierVector F x P anchor (U.atAnchor anchor) (relativeOwner.translate anchor)















end ContinuousRectangleTilings


