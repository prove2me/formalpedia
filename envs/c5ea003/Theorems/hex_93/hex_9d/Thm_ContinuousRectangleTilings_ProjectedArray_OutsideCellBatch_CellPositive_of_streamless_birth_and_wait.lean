-- Prove2me | Theorems.hex_93.hex_9d.Thm_ContinuousRectangleTilings_ProjectedArray_OutsideCellBatch_CellPositive_of_streamless_birth_and_wait
-- name    : ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch.CellPositive.of_streamless_birth_and_wait
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:44:32.214828+00:00
-- url     : https://prove2.me/theorems/939d8d57-e708-541a-9962-f24af9e190fd
-- title:
--   A streamless birth followed by a positive waiting stage
-- statement:
--   A scheduled cell with a positive birth and no outgoing or incoming streams has a positive whole-cell tiling when its actual last slice and stationary parking mask have the stated inventory. The next boundary keeps all old carriers and all newborn carriers with their recorded phases and newborn heights.
-- source:
--   Lean project Theorems/RectangleTilingsCausalOutsideBirthParking.lean, lines 68–146. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, Why the remaining regions tile (lines 194–209).

import Mathlib.Logic.Equiv.Fin.Basic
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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_9d.hex_e2.Def_RectangleTilingsSpatialArrayStages
import Definitions.hex_59.hex_01.Def_RectangleTilingsCausalOutsideWaiting
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_bf.hex_33.Def_RectangleTilingsForwardSuffixGapReadback
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_37.hex_b1.Def_RectangleTilingsCausalOutsideConstruction
import Definitions.hex_cd.hex_84.Def_RectangleTilingsCausalOutsideCellReadback
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Restore the earlier arrays through a genuine birth and join the
adjacent parking; the right-edge seed comes from that same parking. -/

set_option autoImplicit false
set_option maxHeartbeats 5600000
noncomputable section

section
namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch.CellPositive
end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch.CellPositive
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ProjectedArray
open ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch
open ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch.CellPositive

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}
  {P : Finset (Box 4)} {scale : ℕ}

theorem ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch.CellPositive.of_streamless_birth_and_wait (physical : Finset (Site 4)) (prior : Finset (Site 3))
    (k : Fin C.count) (stored born : ArrayBoundary P movie scale)
    (birth park : EventInterval) (hStart : birth.lower = (C.cell k.val).lower)
    (hBetween : birth.upper = park.lower) (hFinish : park.upper = (C.cell k.val).upper)
    (hScale : 0 < scale) (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hPeriod : (M : ℕ) ∣ birth.width) (hBirthHeight : (M : ℕ) ≤ birth.width)
    (hParkHeight : 0 < park.width) (hParkPeriod : (M : ℕ) ∣ park.width)
    (hStored : stored.footprintSupport ⊆ base) (hBorn : born.Fits (base \ stored.footprintSupport) birth.width)
    (hStrict : ∀ p ∈ born.carriers, born.height p < birth.width)
    (remaining released : Finset (Site 3))
    (hRelease : released ⊆ base \ remaining)
    (hReleased : FiniteRegionTiling (deleteAxisPalette P movie) released) :
    let B := OutsideCellBatch.empty (movie := movie) (base := base) k
    let world := cellWorld physical prior B
    let birthMask := world ∩ extrudedRegion movie birth.lower birth.width base
    let parkMask := world ∩ extrudedRegion movie park.lower park.width base
    let held := extrudedRegion movie birth.lower birth.width stored.footprintSupport
    Disjoint birthMask held →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) born (birthMask ∪ held)
      birth.lower birth.width →
    parkMask = extrudedRegion movie park.lower park.width remaining →
    maskedMovieSlice movie (park.lower - 1) world base = remaining ∪ released →
    ∃ next : ArrayBoundary P movie scale, next.carriers = stored.carriers ∪ born.carriers ∧
      (∀ p ∈ stored.carriers, Nat.ModEq M (next.height p) (stored.height p)) ∧
      (∀ p ∈ born.carriers, next.height p = born.height p) ∧ CellPositive physical prior B stored next := by sorry
