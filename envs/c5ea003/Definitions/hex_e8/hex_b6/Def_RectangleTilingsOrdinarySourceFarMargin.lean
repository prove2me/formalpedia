-- Prove2me | Definitions.hex_e8.hex_b6.Def_RectangleTilingsOrdinarySourceFarMargin
-- name    : RectangleTilingsOrdinarySourceFarMargin
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:55:04.821424+00:00
-- url     : https://prove2.me/theorems/e8b6b55f-e0c0-5991-9f20-7d7170fb6a4b
-- title:
--   RectangleTilingsOrdinarySourceFarMargin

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
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_d3.hex_17.Def_RectangleTilingsWallCompiledLiteralCohorts
import Definitions.hex_f8.hex_59.Def_RectangleTilingsWallStartingStage
import Definitions.hex_b4.hex_25.Def_RectangleTilingsStartingCollarPieceWidths
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Keep the late room needed by a collector independent of early wall contact. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings



def EventStreamFarMargin (B : HalfOpenLatticeBox 3) (movie : Fin 4)
    (Q : HalfOpenLatticeBox 4) (normal : Fin 4) (far : ℕ) : Prop :=
  ∀ j, movie.succAbove j = normal →
    (far : ℤ) ≤ Q.lower normal - B.lower j ∨ (far : ℤ) ≤ B.upper j - Q.upper normal

def EventStreamProtectionWithFar (B : HalfOpenLatticeBox 3) (movie : Fin 4)
    (Q : HalfOpenLatticeBox 4) (normal : Fin 4) (buffer late : ℕ) (guard : ℤ) : Prop :=
  EventStreamProtection B movie Q normal buffer guard ∧
    EventStreamFarMargin B movie Q normal (max buffer late)

structure OrdinaryFarRoom (B : HalfOpenLatticeBox 3) (M buffer late mesh : ℕ)
    {ι : Type} (S : Finset ι) (carrierWidth : ι → Fin 3 → ℕ) : Prop where
  splitRoom : ∀ j, 4 * ((max buffer late : ℕ) : ℤ) + (M : ℤ) ≤ B.upper j - B.lower j
  haloRoom : ∀ j, (mesh : ℤ) + 2 * ((max buffer late : ℕ) : ℤ) ≤ B.upper j - B.lower j
  carrierRoom : ∀ p ∈ S, ∀ j, (carrierWidth p j : ℤ) + 2 * ((max buffer late : ℕ) : ℤ) ≤
    B.upper j - B.lower j

namespace EventStreamFarMargin



theorem lower_bound {B : HalfOpenLatticeBox 3} {movie normal : Fin 4}
    {Q : HalfOpenLatticeBox 4} {far floor : ℕ}
    (h : EventStreamFarMargin B movie Q normal far) (hFloor : floor ≤ far) :
    EventStreamFarMargin B movie Q normal floor :=
  fun j hj => (h j hj).imp ((Int.ofNat_le.mpr hFloor).trans ·) ((Int.ofNat_le.mpr hFloor).trans ·)



end EventStreamFarMargin

namespace StartingColumnCollar



end StartingColumnCollar

end ContinuousRectangleTilings


