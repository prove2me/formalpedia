-- Prove2me | Theorems.hex_4f.hex_a1.Thm_ContinuousRectangleTilings_LiteralCohortTags_refinedNativeExterior_eq_compilerExterior
-- name    : ContinuousRectangleTilings.LiteralCohortTags.refinedNativeExterior_eq_compilerExterior
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:17:06.62965+00:00
-- url     : https://prove2.me/theorems/4fa1fa7b-f57b-57b3-a7d5-99006eb5370f
-- title:
--   Equality of the geometric and compiled event exteriors
-- statement:
--   After separating the independently positive starting collars, the geometrically reserved native exterior equals the compiler's exterior outside the parked stock and all cohort and direct arenas.
-- source:
--   Lean project Theorems/RectangleTilingsRefinedEventExteriorReadback.lean, lines 11–114. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_88.hex_c6.Def_RectangleTilingsCohortPhysicalOverlay
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_28.hex_7b.Def_RectangleTilingsStartingCutPartition
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_8b.hex_93.Def_RectangleTilingsStartingCollarStage
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The solved native projected exterior is the exact exterior of the refined event compiler. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

section
namespace ContinuousRectangleTilings.LiteralCohortTags
end ContinuousRectangleTilings.LiteralCohortTags
open ContinuousRectangleTilings
open ContinuousRectangleTilings.LiteralCohortTags

theorem ContinuousRectangleTilings.LiteralCohortTags.refinedNativeExterior_eq_compilerExterior {ι : Type}
    (S : Finset ι) (start : ℤ) (H : ℕ) (level : ι → ℤ) (len : ι → ℕ)
    (anchor : ι → Site 3) (side : ι → Fin 3 → Bool) (f L : ι → Fin 3 → ℕ)
    (base stationary late : Finset (Site 3)) (path : ι → Finset (Site 3))
    (hMeet : ∀ p ∈ S, 0 < len p ∧ level p < start + (H : ℤ) ∧ start < level p + (len p : ℤ))
    (hSize : ∀ p ∈ S, ∀ j, f p j ≤ L p j) :
    let top := start + (H : ℤ)
    let A (p : ι) := openCornerArenas (anchor p) (side p) (f p) (L p)
    let F (p : ι) := (A p).footprint.finsetCells
    let carrier (p : ι) := (A p).carrier.finsetCells
    let terminal (p : ι) := (eventMode S level len start top p).nativeTerminals (anchor p) (side p) (f p) (L p)
    let T := Cut S level len start top
    let D := ↥(startingCollarSlots S level len start top)
    let removed := S.biUnion fun p => terminal p ∪ path p
    let parked := (parkedBandPorts S start H level len).biUnion F ∪ stationary
    ∀ (C : D → StartingColumnCollar) (core : T → Finset (Site 3)),
      let input (z : T) := (groups S level len start top z).biUnion
        (slotTrimmedInput S level len start top F carrier C)
      let arena (z : T) := input z ∪ core z
      let direct (t : D) := (C t).directBase
      let directCore := Finset.univ.biUnion fun t => (C t).directCore
      (∀ t, (C t).original.gTerminal = slotRawInput S level len start top F carrier t.val) →
      (∀ t, (C t).footprintWidth 1 + (C t).collarWidth 0 ≤ (C t).carrierWidth 1) →
      (∀ t, (C t).footprintWidth 2 + (C t).collarWidth 1 ≤ (C t).carrierWidth 2) →
      Finset.univ.biUnion core = (S.biUnion path) ∪ late →
      base \ (((stationary ∪ late) ∪ removed) ∪ directCore) =
        (base \ parked) \ Finset.univ.biUnion (Sum.elim arena direct) := by sorry
