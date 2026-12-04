-- Prove2me | Definitions.hex_06.hex_19.Def_RectangleTilingsActualFamilyEndpointPadding
-- name    : RectangleTilingsActualFamilyEndpointPadding
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:57:18.854726+00:00
-- url     : https://prove2.me/theorems/061937c0-971b-5912-954a-4bb49d835c71
-- title:
--   RectangleTilingsActualFamilyEndpointPadding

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
import Definitions.hex_8d.hex_f5.Def_RectangleTilingsAnchorClasses
import Definitions.hex_47.hex_55.Def_RectangleTilingsActualCarrierClasses
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Actual endpoint padding of compressed aligned families

Both outer endpoints of an aligned family come from completed grid-class
boundaries. Their witnesses are controlled by the real common owner domain.
Incidence refinement then protects the internal bounded-core endpoint.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

def AlignedAnchorClass.lastAxisIndex {d : ℕ} (C : AlignedAnchorClass d) (i : Fin d) : Offset C.count :=
  Function.update C.zeroIndex i ⟨(C.count i : ℕ) - 1,
    Nat.sub_lt (show 0 < (C.count i : ℕ) from (C.count i).property) (by decide)⟩











end ContinuousRectangleTilings


