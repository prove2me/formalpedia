-- Prove2me | Definitions.hex_ee.hex_c1.Def_RectangleTilingsSignedPalettes
-- name    : RectangleTilingsSignedPalettes
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:44:02.789935+00:00
-- url     : https://prove2.me/theorems/eec1fd62-9220-5e96-bc45-55598978639d
-- title:
--   RectangleTilingsSignedPalettes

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
import Definitions.hex_66.hex_1b.Def_RectangleTilingsTaggedRunOverlay
import Definitions.hex_e5.hex_77.Def_RectangleTilingsCompactRelocation
import Definitions.hex_eb.hex_fc.Def_RectangleTilingsCompactPacketReduction
import Definitions.hex_3f.hex_b1.Def_RectangleTilingsRunRequestTransport
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting

/-!
# Signed compact moves and protected core/rod palettes

Both directions of relocation retain the original endpoint runs.  The
geometric palette allows a different side of the local plane in each free
coordinate; the long run coordinate of a rod is never constrained or moved.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

/-- One physical move, retaining its nonnegative sweep and direction. -/
structure SignedCompactMove (d : ℕ) where
  base : HalfOpenLatticeBox d
  axis : Fin d
  distance : ℕ
  forward : Bool

def SignedCompactMove.source {d : ℕ} (S : SignedCompactMove d) : HalfOpenLatticeBox d :=
  if S.forward then S.base else S.base.translate (Pi.single S.axis (S.distance : ℤ))

def SignedCompactMove.target {d : ℕ} (S : SignedCompactMove d) : HalfOpenLatticeBox d :=
  if S.forward then S.base.translate (Pi.single S.axis (S.distance : ℤ)) else S.base

def SignedCompactMove.hull {d : ℕ} (S : SignedCompactMove d) : HalfOpenLatticeBox d :=
  compactRelocationHull S.base S.axis S.distance

def SignedCompactMove.endpointRun {d : ℕ} (S : SignedCompactMove d) (upper : Bool) :
    HalfOpenLatticeBox d :=
  compactRelocationRun S.base S.axis S.distance upper

/-- The signed correction is still given by two literal physical runs. -/
def SignedCompactMove.correction {d nearFactor gap : ℕ}
    (S : SignedCompactMove d) (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (P : Finset (Box d)) (H : HalfOpenLatticeBox d) : RectangleChargeRing P :=
  let lower := actualCarrierVector F x P (runGeometryCells (S.endpointRun false)) H
  let upper := actualCarrierVector F x P (runGeometryCells (S.endpointRun true)) H
  if S.forward then lower - upper else upper - lower









def signedCompactPaletteStage {d : ℕ} (B : HalfOpenLatticeBox d) (z : Site d)
    (k : ℕ) : HalfOpenLatticeBox d :=
  B.translate (fun j => if j.val < k then z j else 0)







theorem signedCompactPaletteStage_nested {d : ℕ} (B stratum : HalfOpenLatticeBox d)
    (z : Site d) (hB : B.IsNestedIn stratum) (hLast : (B.translate z).IsNestedIn stratum)
    (k : ℕ) : (signedCompactPaletteStage B z k).IsNestedIn stratum := by
  intro j
  by_cases hj : j.val < k
  · simpa only [signedCompactPaletteStage, HalfOpenLatticeBox.translate, Pi.add_apply,
      if_pos hj] using hLast j
  · simpa only [signedCompactPaletteStage, HalfOpenLatticeBox.translate, Pi.add_apply,
      if_neg hj, zero_add] using hB j







theorem signedCompactPalettePlacement_tiling {d : ℕ} {P : Finset (Box d)}
    (B : HalfOpenLatticeBox d) (z : Site d) (h : FiniteRegionTiling P (runGeometryCells B)) :
    FiniteRegionTiling P (runGeometryCells (B.translate z)) := by
  rw [runGeometryCells_translate_image]
  exact h.translate_image z

end ContinuousRectangleTilings


