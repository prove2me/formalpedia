-- Prove2me | Definitions.hex_2c.hex_63.Def_RectangleTilingsProtectedFamilyMerging
-- name    : RectangleTilingsProtectedFamilyMerging
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T05:16:04.947506+00:00
-- url     : https://prove2.me/theorems/2c63239e-2f9f-577b-9a0b-744da48f6c3c
-- title:
--   RectangleTilingsProtectedFamilyMerging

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
import Definitions.hex_d6.hex_d8.Def_RectangleTilingsActualSelectedClassCatalogue
import Definitions.hex_9a.hex_07.Def_RectangleTilingsRelativeProtectedPackets
import Definitions.hex_b1.hex_79.Def_RectangleTilingsProtectedFamilySelection
import Definitions.hex_2d.hex_e9.Def_RectangleTilingsCoherentPositivePaletteSelection
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Merge actual private compact component families

Distinct component request slots and actual endpoint separation prove all
cross-family disjointness at the common owner anchor. The resulting family
retains the exact sum of the component owner vectors and carrier counts.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical





namespace RelativeProtectedPacketFamily

section

variable {P : Finset (Box 4)} {movie : Fin 4} {window extent pitch clearance : ℕ}
    {ι : Type*} (S : Finset ι)
    (family : ι → RelativeProtectedPacketFamily P movie window extent pitch clearance)
    (hcross : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → ∀ U ∈ (family j).packets, ∀ V ∈ (family k).packets,
      Disjoint U.positiveRegion.region V.positiveRegion.region)

def merge : RelativeProtectedPacketFamily P movie window extent pitch clearance where
  packets := S.biUnion (fun j => (family j).packets)
  disjoint := by
    intro U hU V hV hne
    obtain ⟨j, hj, hU⟩ := Finset.mem_biUnion.mp hU
    obtain ⟨k, hk, hV⟩ := Finset.mem_biUnion.mp hV
    by_cases he : j = k
    · subst k
      exact (family j).disjoint hU hV hne
    · exact hcross j hj k hk he U hU V hV











end

end RelativeProtectedPacketFamily



end ContinuousRectangleTilings


