-- Prove2me | Definitions.hex_85.hex_2e.Def_RectangleTilingsActualSourceCurrentKeys
-- name    : RectangleTilingsActualSourceCurrentKeys
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T05:20:57.385721+00:00
-- url     : https://prove2.me/theorems/852eb7aa-9b9c-5023-b34d-178b5414d5f4
-- title:
--   RectangleTilingsActualSourceCurrentKeys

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
import Definitions.hex_47.hex_6e.Def_RectangleTilingsCompactSourceTargets
import Definitions.hex_76.hex_54.Def_RectangleTilingsWholeClassRunTuples
import Definitions.hex_d1.hex_20.Def_RectangleTilingsWholeClassLocalCodes
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_f6.hex_6e.Def_RectangleTilingsChosenActiveRunRequests
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_9e.hex_f8.Def_RectangleTilingsOriginalRunSourceTargets
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_5e.hex_d4.Def_RectangleTilingsActualRunRequests

/-!
# A finite key for the entire tagged actual source current

All outer signed coefficient copies retain their own macrobox, phase and
whole-class lookup table. The physical compact and original-run targets
factor through the resulting finite key. Its cardinality is used only
for coherent selection after the geometric scale has been fixed.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

section

variable {I : Type*} [Fintype I] {P : Finset (Box 4)} {M base h0 A window N : ℕ}
    {nearFactor gap : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap)
    (boxes : I → Box 4)
    (selected : ∀ tag, WholeClassSelectorFamily P (boxes tag) M base h0 A window N)
    (codes : I → Finset ℕ)
    (catalogue : ∀ tag, Finset (Option (WholeClassRunTuple P (boxes tag) M base h0 A window N)))
    (hbound : ∀ tag x p code, code ∈ codes tag → wholeClassLookupValue (selected tag) x p code ∈ catalogue tag)

abbrev ActualSourceCurrentKey (L : ℕ) :=
  NormalizedCoarseChartCode 4 L (L + 3 * F.scale) ×
    (∀ tag, WholeClassLookupCode (codes tag) (catalogue tag))

def actualSourceCurrentKey (L : ℕ) (x : FreeBinaryShift 4) (p : Site 4) :
    ActualSourceCurrentKey F boxes codes catalogue L :=
  (normalizedCoarseChartCode F L x p, fun tag =>
    wholeClassLookupCode (selected tag) (codes tag) (catalogue tag) (hbound tag) x p)





def taggedActualSourceTarget {reach : ℕ} (margin : ℕ)
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : I → Bool)
    (x : FreeBinaryShift 4) (p : Site 4) (H : HalfOpenLatticeBox 4) : RectangleChargeRing P :=
  ∑ tag, (compactSourceTarget (reach := reach) F margin (selected tag) (negative tag) x p H +
    originalRunSourceTarget (reach := reach) F margin (selected tag) hM (negative tag) x p H)



end

/-- Factor a complete vector through a key only after its constancy on
each actual key fibre has been proved. Unrealized keys receive zero. -/
def realizedKeyTarget {X Key H G : Type*} [Zero G]
    (key : X → Key) (target : X → H → G) (k : Key) (h : H) : G :=
  if hk : ∃ x, key x = k then target hk.choose h else 0





end ContinuousRectangleTilings


