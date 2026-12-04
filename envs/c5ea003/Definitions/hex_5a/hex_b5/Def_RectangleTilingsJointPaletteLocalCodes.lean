-- Prove2me | Definitions.hex_5a.hex_b5.Def_RectangleTilingsJointPaletteLocalCodes
-- name    : RectangleTilingsJointPaletteLocalCodes
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T05:09:02.855728+00:00
-- url     : https://prove2.me/theorems/5ab5e825-ce87-5b5f-a99b-b73948c01407
-- title:
--   RectangleTilingsJointPaletteLocalCodes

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
import Definitions.hex_2d.hex_e9.Def_RectangleTilingsCoherentPositivePaletteSelection
import Definitions.hex_2c.hex_29.Def_RectangleTilingsDirectionalResidualTranslation
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Finite local codes for the actual joint private colors

Candidate descriptors admit a global finite catalogue at each fixed
regulated scale. Restricting bounded private colors to that catalogue on
a finite relative cube gives a finite, locally constant, equivariant key.
This catalogue is used for coherent selection only; physical carrier-count
and bounded-width constants continue to be chosen before `G` and scale.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Topology Classical





abbrev ColoredRequestLocalCode (window : ℕ) (catalogue : Finset ℕ) (colors : ℕ) :=
  ↥(latticeCube 4 window) → ↥catalogue → Option (Fin colors)

def coloredRequestLocalCode
    (requests : FreeBinaryShift 4 → Site 4 → Finset ℕ)
    (color : FreeBinaryShift 4 → Site 4 → ℕ → ℕ) (window colors : ℕ) (catalogue : Finset ℕ)
    (hbound : ∀ x p k, k ∈ requests x p → color x p k < colors)
    (x : FreeBinaryShift 4) (p : Site 4) : ColoredRequestLocalCode window catalogue colors :=
  fun delta code => if h : code.val ∈ requests x (p + delta.val) then
    some ⟨color x (p + delta.val) code.val, hbound x _ _ h⟩ else none







end ContinuousRectangleTilings


