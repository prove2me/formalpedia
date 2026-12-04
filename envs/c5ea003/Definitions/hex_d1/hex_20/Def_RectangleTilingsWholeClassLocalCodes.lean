-- Prove2me | Definitions.hex_d1.hex_20.Def_RectangleTilingsWholeClassLocalCodes
-- name    : RectangleTilingsWholeClassLocalCodes
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T05:19:22.519486+00:00
-- url     : https://prove2.me/theorems/d120c15c-16a1-5819-a06c-a33a742fa876
-- title:
--   RectangleTilingsWholeClassLocalCodes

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
import Definitions.hex_98.hex_77.Def_RectangleTilingsActualSelectedEdgeCatalogue
import Definitions.hex_76.hex_54.Def_RectangleTilingsWholeClassRunTuples
import Definitions.hex_f6.hex_6e.Def_RectangleTilingsChosenActiveRunRequests
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-!
# Finite local codes retaining actual selected whole-class tuples

Only finitely many descriptor lookups occur in a fixed candidate catalogue.
Their selected values lie in a finite union of the selector's finite ranges.
Recording those values in the source key proves exact tuple readback without
assuming that every local selector factors through the coarse chart alone.
The catalogue is used for selection after scale, never for packet bounds.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Topology Classical

section

variable {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (selected : WholeClassSelectorFamily P R M base h0 A window N)

def wholeClassLookupValue (x : FreeBinaryShift 4) (p : Site 4) (code : ℕ) :
    Option (WholeClassRunTuple P R M base h0 A window N) :=
  match decodeRunCandidateCoordinates R code with
  | none => none
  | some c => selected c.sourcePhase c.rank x (p + c.source.lower)







abbrev WholeClassLookupCode (codes : Finset ℕ)
    (catalogue : Finset (Option (WholeClassRunTuple P R M base h0 A window N))) := ↥codes → ↥catalogue

def wholeClassLookupCode (codes : Finset ℕ)
    (catalogue : Finset (Option (WholeClassRunTuple P R M base h0 A window N)))
    (hbound : ∀ x p code, code ∈ codes → wholeClassLookupValue selected x p code ∈ catalogue)
    (x : FreeBinaryShift 4) (p : Site 4) : WholeClassLookupCode codes catalogue :=
  fun code => ⟨wholeClassLookupValue selected x p code.val, hbound x p code.val code.property⟩







end



end ContinuousRectangleTilings


