-- Prove2me | Definitions.hex_17.hex_59.Def_RectangleTilingsProtectedCorePlacement
-- name    : RectangleTilingsProtectedCorePlacement
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:50:20.457701+00:00
-- url     : https://prove2.me/theorems/17592475-7e12-53d1-8f15-9d16e5871546
-- title:
--   RectangleTilingsProtectedCorePlacement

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
import Definitions.hex_01.hex_e2.Def_RectangleTilingsProtectedPalettes
import Definitions.hex_ee.hex_c1.Def_RectangleTilingsSignedPalettes
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry

/-!
# Constructing protected cores with literal corrections

Private palette placement is derived from endpoint room.  The result retains
the signed physical moves, their sweep boxes, both endpoint runs, and their
boundary padding.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical



structure ProtectedCoreRelocation (M : ℕ) (B stratum : HalfOpenLatticeBox 4)
    (center : Site 4) (extent pitch clearance padding : ℤ)
    (cuts : Finset (Fin 4)) (slot : ℕ) where
  shift : Site 4
  fixed : ∀ i ∈ cuts, shift i = 0
  period : ∀ i, (M : ℤ) ∣ shift i
  nested : (B.translate shift).IsNestedIn stratum
  palette : ProtectedCorePalette (B.translate shift) center extent pitch clearance cuts slot
  padded : BoxEndpointsPadded (B.translate shift) stratum padding
  move : Fin 4 → SignedCompactMove 4
  axis : ∀ i, (move i).axis = i
  distance : ∀ i, (move i).distance = (shift i).natAbs
  source : ∀ i, (move i).source = signedCompactPaletteStage B shift i.val
  target : ∀ i, (move i).target = signedCompactPaletteStage B shift (i.val + 1)
  sweep : ∀ i, (move i).hull.IsNestedIn stratum
  correction_nested : ∀ i upper, ((move i).endpointRun upper).IsNestedIn stratum
  correction_padded : ∀ i upper, BoxEndpointsPadded ((move i).endpointRun upper) stratum padding



theorem ProtectedCoreRelocation.tiling {M : ℕ} {P : Finset (Box 4)}
    {B stratum : HalfOpenLatticeBox 4} {center : Site 4} {extent pitch clearance padding : ℤ}
    {cuts : Finset (Fin 4)} {slot : ℕ}
    (T : ProtectedCoreRelocation M B stratum center extent pitch clearance padding cuts slot)
    (h : FiniteRegionTiling P (runGeometryCells B)) :
    FiniteRegionTiling P (runGeometryCells (B.translate T.shift)) :=
  signedCompactPalettePlacement_tiling B T.shift h





end ContinuousRectangleTilings


