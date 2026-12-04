-- Prove2me | Definitions.hex_b9.hex_f5.Def_RectangleTilingsOpenCornerGridPorts
-- name    : RectangleTilingsOpenCornerGridPorts
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:26:02.746488+00:00
-- url     : https://prove2.me/theorems/b9f50888-da96-53ac-946a-ff22c196f794
-- title:
--   RectangleTilingsOpenCornerGridPorts

import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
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
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_42.hex_84.Def_RectangleTilingsOpenCornerExitLinks
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Aligned first rooms at literal physical exit cuts

An outward straight link uses a bounded longitudinal span and
two transverse offsets. Rounding the three lengths or offsets
puts the next room on the common grid without shifting the
original exit cut, including for a reflected exit.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton





/-- The literal oriented exit has coordinate `cut`, independent of
the orientation. Other coordinates provide the transverse window. -/
def openCornerGridExitLink (anchor : Site 3) (s : Fin 3 → Bool) (i : Fin 3) (cut : ℤ)
    (q : Fin 3 → ℕ) (width span : ℕ) : HalfOpenLatticeBox 3 :=
  openCornerBox anchor s (fun j => if j = i then cut else (q j : ℤ))
    (fun j => if j = i then cut + span else (q j : ℤ) + width)













end ContinuousRectangleTilings


