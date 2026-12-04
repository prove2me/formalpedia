-- Prove2me | Theorems.hex_fc.hex_db.Thm_ContinuousRectangleTilings_LiteralCohortTags_physicalBand_punctures_prefill_eq_cohortPrefixes_parked
-- name    : ContinuousRectangleTilings.LiteralCohortTags.physicalBand_punctures_prefill_eq_cohortPrefixes_parked
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T08:14:48.897645+00:00
-- url     : https://prove2.me/theorems/fcdbeb77-6b62-5f3d-86ce-048cdc8b78d2
-- title:
--   Physical band inventory from literal cohort prefixes
-- statement:
--   Inside a movie band, the union of the clipped physical punctures and prefilled cells equals the union of the literal prefixes attached to cohort cuts and the full-height extrusion of the parked band ports.
-- source:
--   Lean project Theorems/RectangleTilingsCohortPhysicalOverlay.lean, lines 167–250. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192).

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
import Definitions.hex_88.hex_c6.Def_RectangleTilingsCohortPhysicalOverlay
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_88.hex_2c.Def_RectangleTilingsLiteralCohortConverter
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Reconstruct the original punctures from the literal F/G event cuts. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings



section
namespace ContinuousRectangleTilings.LiteralCohortTags
end ContinuousRectangleTilings.LiteralCohortTags
open ContinuousRectangleTilings
open ContinuousRectangleTilings.LiteralCohortTags

variable {ι : Type}

theorem ContinuousRectangleTilings.LiteralCohortTags.physicalBand_punctures_prefill_eq_cohortPrefixes_parked
    (S : Finset ι) (i : Fin 4) (start : ℤ) (H : ℕ)
    (level : ι → ℤ) (len : ι → ℕ) (F C : ι → Finset (Site 3)) (hF : ∀ t ∈ S, F t ⊆ C t) :
    let top := start + (H : ℤ)
    let prefixes := (Finset.univ : Finset (Cut S level len start top)).biUnion fun z =>
      literalPrefixRegion i start z.val (cohortPrefixBase S level len start top F C z)
    physicalBandPunctures S i start H level len F ∪ physicalBandPrefill S i start H level len C =
      prefixes ∪ extrudedRegion i start H ((parkedBandPorts S start H level len).biUnion F) := by sorry
