-- Prove2me | Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
-- name    : RectangleTilingsStartingColumnCollarGeometry
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:58:19.249348+00:00
-- url     : https://prove2.me/theorems/5db565ca-8adf-5048-93c6-2b97d76c6cfa
-- title:
--   RectangleTilingsStartingColumnCollarGeometry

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.MonoidAlgebra.Lift
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Exact two-face collar at a physical column that persists after a starting cut. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings

/-- The directions are the paper's free x axis and the two sides of
the actual G terminal. The signs record literal outer wall contacts. -/
structure StartingColumnCollar where
  anchor : Site 3
  reflected : Fin 3 → Bool
  footprintWidth : Fin 3 → ℕ
  carrierWidth : Fin 3 → ℕ
  collarWidth : Fin 2 → ℕ
  extensionWidth : Fin 2 → ℕ

namespace StartingColumnCollar

variable (C : StartingColumnCollar)

def original : OpenCornerArenas := openCornerArenas C.anchor C.reflected C.footprintWidth C.carrierWidth

def normal (k : Fin 2) : Fin 3 := k.succ

/-- The two extended face prisms carry the collar sources. -/
def face : Fin 2 → HalfOpenLatticeBox 3 :=
  ![openCornerRect C.anchor C.reflected 0 (C.footprintWidth 0 + C.extensionWidth 0 : ℕ)
      (C.footprintWidth 1) (C.footprintWidth 1 + C.collarWidth 0 : ℕ) 0 (C.footprintWidth 2),
    openCornerRect C.anchor C.reflected 0 (C.footprintWidth 0 + C.extensionWidth 1 : ℕ)
      0 (C.footprintWidth 1) (C.footprintWidth 2) (C.footprintWidth 2 + C.collarWidth 1 : ℕ)]

/-- Only these free-side intervals are added to the lower network. -/
def extension : Fin 2 → HalfOpenLatticeBox 3 :=
  ![openCornerRect C.anchor C.reflected (C.footprintWidth 0) (C.footprintWidth 0 + C.extensionWidth 0 : ℕ)
      (C.footprintWidth 1) (C.footprintWidth 1 + C.collarWidth 0 : ℕ) 0 (C.footprintWidth 2),
    openCornerRect C.anchor C.reflected (C.footprintWidth 0) (C.footprintWidth 0 + C.extensionWidth 1 : ℕ)
      0 (C.footprintWidth 1) (C.footprintWidth 2) (C.footprintWidth 2 + C.collarWidth 1 : ℕ)]

def corner : HalfOpenLatticeBox 3 :=
  openCornerRect C.anchor C.reflected 0 (C.footprintWidth 0)
    (C.footprintWidth 1) (C.footprintWidth 1 + C.collarWidth 0 : ℕ)
    (C.footprintWidth 2) (C.footprintWidth 2 + C.collarWidth 1 : ℕ)

/-- The two remaining G slabs lie beyond the collar in y or z. -/
def far : Fin 2 → HalfOpenLatticeBox 3 :=
  ![openCornerRect C.anchor C.reflected 0 (C.footprintWidth 0)
      (C.footprintWidth 1 + C.collarWidth 0 : ℕ) (C.carrierWidth 1) 0 (C.carrierWidth 2),
    openCornerRect C.anchor C.reflected 0 (C.footprintWidth 0) 0 (C.footprintWidth 1 + C.collarWidth 0 : ℕ)
      (C.footprintWidth 2 + C.collarWidth 1 : ℕ) (C.carrierWidth 2)]

def upperPiece : Fin 5 → HalfOpenLatticeBox 3 := ![C.face 0, C.face 1, C.corner, C.far 0, C.far 1]





theorem face_normal_width (k : Fin 2) :
    (C.face k).upper (normal k) - (C.face k).lower (normal k) = (C.collarWidth k : ℤ) := by
  fin_cases k <;> simp [face, normal, openCornerRect_width, Nat.cast_add]

theorem corner_width_y : C.corner.upper 1 - C.corner.lower 1 = (C.collarWidth 0 : ℤ) := by
  simp [corner, openCornerRect_width, Nat.cast_add]

theorem corner_width_z : C.corner.upper 2 - C.corner.lower 2 = (C.collarWidth 1 : ℤ) := by
  simp [corner, openCornerRect_width, Nat.cast_add]

theorem extension_width_x (k : Fin 2) :
    (C.extension k).upper 0 - (C.extension k).lower 0 = (C.extensionWidth k : ℤ) := by
  fin_cases k <;> simp [extension, openCornerRect_width, Nat.cast_add]

theorem extension_normal_width (k : Fin 2) :
    (C.extension k).upper (normal k) - (C.extension k).lower (normal k) = (C.collarWidth k : ℤ) := by
  fin_cases k <;> simp [extension, normal, openCornerRect_width, Nat.cast_add]











end StartingColumnCollar
end ContinuousRectangleTilings


