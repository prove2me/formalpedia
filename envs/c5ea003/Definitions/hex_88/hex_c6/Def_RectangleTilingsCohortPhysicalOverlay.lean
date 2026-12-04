-- Prove2me | Definitions.hex_88.hex_c6.Def_RectangleTilingsCohortPhysicalOverlay
-- name    : RectangleTilingsCohortPhysicalOverlay
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:03:53.93561+00:00
-- url     : https://prove2.me/theorems/88c6a85c-960a-5a23-8aab-480a891bc658
-- title:
--   RectangleTilingsCohortPhysicalOverlay

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_88.hex_2c.Def_RectangleTilingsLiteralCohortConverter
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift

/-! Reconstruct the original punctures from the literal F/G event cuts. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace ContinuousRectangleTilings



namespace LiteralCohortTags

variable {ι : Type}

def physicalBandPunctures (S : Finset ι) (i : Fin 4) (start : ℤ) (H : ℕ)
    (level : ι → ℤ) (len : ι → ℕ) (F : ι → Finset (Site 3)) : Finset (Site 4) :=
  S.biUnion fun t => extrudedRegion i (level t) (len t) (F t) ∩ extrudedRegion i start H (F t)

def physicalBandPrefill (S : Finset ι) (i : Fin 4) (start : ℤ) (H : ℕ)
    (level : ι → ℤ) (len : ι → ℕ) (C : ι → Finset (Site 3)) : Finset (Site 4) :=
  (S.filter fun t => 0 < len t ∧ start < level t ∧ level t < start + (H : ℤ)).biUnion
    fun t => literalPrefixRegion i start (level t) (C t)

def parkedBandPorts (S : Finset ι) (start : ℤ) (H : ℕ)
    (level : ι → ℤ) (len : ι → ℕ) : Finset ι :=
  S.filter fun t => 0 < len t ∧ level t < start + (H : ℤ) ∧ start + (H : ℤ) ≤ level t + (len t : ℤ)

def cohortPrefixBase (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (F C : ι → Finset (Site 3)) (z : Cut S level len start top) : Finset (Site 3) :=
  (groups S level len start top z).biUnion fun t =>
    if t.val.2 then F t.val.1 else C t.val.1 \ F t.val.1















end LiteralCohortTags

end ContinuousRectangleTilings


