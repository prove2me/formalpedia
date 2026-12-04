-- Prove2me | Definitions.hex_01.hex_e2.Def_RectangleTilingsProtectedPalettes
-- name    : RectangleTilingsProtectedPalettes
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:49:40.896888+00:00
-- url     : https://prove2.me/theorems/01e22e6b-4bb8-5ceb-928a-23bb89985f5d
-- title:
--   RectangleTilingsProtectedPalettes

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
import Definitions.hex_ee.hex_c1.Def_RectangleTilingsSignedPalettes
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Geometric separation of core packets and literal face rods

Private indices are used simultaneously in every bounded free coordinate.
This includes two rods whose face and run directions are exchanged.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

/-- Private slots on either side of one coarse coordinate plane. -/
def protectedLaneLower (center pitch clearance : ℤ) (slot : ℕ) (positive : Bool) : ℤ :=
  if positive then center + clearance + (slot : ℤ) * pitch
  else center - clearance - ((slot : ℤ) + 1) * pitch

def InProtectedLane {d : ℕ} (B : HalfOpenLatticeBox d) (center : Site d)
    (pitch clearance : ℤ) (slot : ℕ) (positive : Bool) (i : Fin d) : Prop :=
  protectedLaneLower (center i) pitch clearance slot positive ≤ B.lower i ∧
    B.upper i ≤ protectedLaneLower (center i) pitch clearance slot positive + pitch







structure ProtectedCorePalette (B : HalfOpenLatticeBox 4) (center : Site 4)
    (extent pitch clearance : ℤ) (cuts : Finset (Fin 4)) (slot : ℕ) where
  side : Fin 4 → Bool
  cut_tube : ∀ i ∈ cuts, center i - extent ≤ B.lower i ∧ B.upper i ≤ center i + extent
  free_lane : ∀ i ∉ cuts, InProtectedLane B center pitch clearance slot (side i) i

structure ProtectedRodPalette (B : HalfOpenLatticeBox 4) (center : Site 4)
    (extent pitch clearance : ℤ) (face run : Fin 4) (slot : ℕ) where
  side : Fin 4 → Bool
  face_tube : center face - extent ≤ B.lower face ∧ B.upper face ≤ center face + extent
  free_lane : ∀ i, i ≠ face → i ≠ run →
    InProtectedLane B center pitch clearance slot (side i) i







/-- A boundary gap is either zero or at least the prescribed padding. -/
def EndpointBoundaryPadded (lo hi padding point : ℤ) : Prop :=
  (point = lo ∨ lo + padding ≤ point) ∧ (point = hi ∨ point + padding ≤ hi)

def BoxEndpointsPadded {d : ℕ} (B stratum : HalfOpenLatticeBox d) (padding : ℤ) : Prop :=
  ∀ i, EndpointBoundaryPadded (stratum.lower i) (stratum.upper i) padding (B.lower i) ∧
    EndpointBoundaryPadded (stratum.lower i) (stratum.upper i) padding (B.upper i)





end ContinuousRectangleTilings


