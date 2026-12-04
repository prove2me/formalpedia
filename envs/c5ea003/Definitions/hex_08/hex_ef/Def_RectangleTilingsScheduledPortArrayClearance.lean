-- Prove2me | Definitions.hex_08.hex_ef.Def_RectangleTilingsScheduledPortArrayClearance
-- name    : RectangleTilingsScheduledPortArrayClearance
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:17:59.166307+00:00
-- url     : https://prove2.me/theorems/08efdaee-e67d-5443-8d8f-15ab946f270a
-- title:
--   RectangleTilingsScheduledPortArrayClearance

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
import Definitions.hex_af.hex_d6.Def_RectangleTilingsShoulderedSelectedPreparedWallEvent
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Read late array clearance on the actual emitted array inventory. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray

theorem scheduledPort_clears_mergedArrayInventory
    {P : Finset (Box 4)} {movie : Fin 4} {scale requested mesh arrayGap : ℕ}
    {τ : Type} [Fintype τ] (X : HalfOpenLatticeBox 3)
    (inventory : ArrayBoundary P movie scale) (localArrays : τ → ArrayBoundary P movie scale)
    (hCarriers : inventory.carriers = Finset.univ.biUnion (fun z => (localArrays z).carriers))
    (hAtoms : ∀ z p, p ∈ (localArrays z).carriers → inventory.atom p = (localArrays z).atom p)
    (hLarge : requested ≤ mesh + arrayGap)
    (hClear : ∃ owner : Option τ, ∀ z, ∀ p ∈ (localArrays z).carriers,
      X.SeparatedBy (arrayFootprint movie ((localArrays z).atom p) scale)
        (ordinaryArrayPortGap owner z requested mesh arrayGap)) :
    ∀ p ∈ inventory.carriers, X.SeparatedBy (arrayFootprint movie (inventory.atom p) scale) (requested : ℤ) := by
  intro p hp
  rw [hCarriers] at hp
  obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨owner, hOwner⟩ := hClear
  rw [hAtoms z p hz]
  exact (hOwner z p hz).lower_gap (le_ordinaryArrayPortGap owner z hLarge)

end ContinuousRectangleTilings.LiteralCohortTags


