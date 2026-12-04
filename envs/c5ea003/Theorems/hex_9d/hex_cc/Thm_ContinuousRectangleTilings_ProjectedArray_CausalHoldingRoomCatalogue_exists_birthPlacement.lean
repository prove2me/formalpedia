-- Prove2me | Theorems.hex_9d.hex_cc.Thm_ContinuousRectangleTilings_ProjectedArray_CausalHoldingRoomCatalogue_exists_birthPlacement
-- name    : ContinuousRectangleTilings.ProjectedArray.CausalHoldingRoomCatalogue.exists_birthPlacement
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T12:03:19.402477+00:00
-- url     : https://prove2.me/theorems/9dcc4e35-70d7-589b-adaa-bac849bbc270
-- title:
--   Endpoint placement of the actual newborn array
-- statement:
--   If the causal room catalogue records each carrier's literal birth cut and event tag, the actual born boundary has an endpoint placement in its assigned rooms. In the reversed direction the theorem uses the waiting dual, and every returned carrier is tagged by the original scheduled event.
-- source:
--   Lean project Theorems/RectangleTilingsCausalBirthPlacement.lean, lines 19–77. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192).

import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_4b.hex_29.Def_RectangleTilingsScheduledEventEndpointRooms
import Definitions.hex_87.hex_51.Def_RectangleTilingsOrdinaryRecodingRegistry
import Definitions.hex_fb.hex_1f.Def_RectangleTilingsCausalHoldingRoomCatalogue
import Definitions.hex_ed.hex_dc.Def_RectangleTilingsCausalOrdinaryArrayState
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_e5.hex_40.Def_RectangleTilingsRealizedParkedWaitingCell
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_77.hex_ab.Def_RectangleTilingsEndpointArrayPlacement
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Recover the exact endpoint tag from the slot that actually emitted each
array carrier, then read the reflected phase for the right-hand placement. -/
set_option autoImplicit false
set_option maxHeartbeats 7200000
noncomputable section

section
namespace ContinuousRectangleTilings.ProjectedArray.CausalHoldingRoomCatalogue
end ContinuousRectangleTilings.ProjectedArray.CausalHoldingRoomCatalogue
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ProjectedArray
open ContinuousRectangleTilings.ProjectedArray.CausalHoldingRoomCatalogue

open LiteralCohortTags
open scoped Classical

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {M : ℕ+} {events mesh gap : ℕ}
  {room : MovieEndpointTag M events → HalfOpenLatticeBox 3} {born : ArrayBoundary P movie scale}

theorem ContinuousRectangleTilings.ProjectedArray.CausalHoldingRoomCatalogue.exists_birthPlacement (H : CausalHoldingRoomCatalogue room mesh gap born)
    (event : Fin events) (reverse : Bool) (birth : EventInterval) (cut : H.Slot → ℤ)
    (hTag : ∀ z, H.owner z = scheduledEventEndpointTag M event reverse birth.lower birth.width (cut z))
    (hHeight : ∀ z p, p ∈ (H.template z).carriers → born.height p = (cut z - birth.lower).toNat)
    {base : Finset (Site 3)} (hFit : born.Fits base birth.width) (hPeriod : (M : ℕ) ∣ birth.width) :
    let A := if reverse then born.waitingDual M else born
    ∃ X : EndpointArrayPlacement room reverse gap A, ∀ p ∈ A.carriers, (X.tag p).1 = some event := by sorry
