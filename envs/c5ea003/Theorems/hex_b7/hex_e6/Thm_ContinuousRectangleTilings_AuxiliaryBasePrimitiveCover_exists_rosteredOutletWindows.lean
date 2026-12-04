-- Prove2me | Theorems.hex_b7.hex_e6.Thm_ContinuousRectangleTilings_AuxiliaryBasePrimitiveCover_exists_rosteredOutletWindows
-- name    : ContinuousRectangleTilings.AuxiliaryBasePrimitiveCover.exists_rosteredOutletWindows
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T07:33:21.447732+00:00
-- url     : https://prove2.me/theorems/b7e69666-ca8f-553d-8f71-f1c9562cea3b
-- title:
--   Choosing separated periodic windows in a primitive cover
-- statement:
--   Let a three-dimensional primitive cover have enough transverse width for the endpoint-avoidance budget. Given finitely many foreign boxes of bounded transverse widths within that budget, choose one period-divisible transverse offset for each core box. Every family of windows starting at those offsets and satisfying the same width bound has the required wall margins and separates pairwise and from all foreign boxes by the prescribed clearance.
-- source:
--   Lean project Theorems/RectangleTilingsRosteredCapCoreOutlets.lean, lines 28–120.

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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Assign literal cap outlet positions to wide primitive rooms before
choosing the residues of the outlet widths. Every pair has a common
projected transverse direction, even when their normals differ. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.AuxiliaryBasePrimitiveCover.exists_rosteredOutletWindows
    {M minimum bound : ℕ} {V : Finset (Site 3)}
    (H : AuxiliaryBasePrimitiveCover M minimum bound V)
    {ι : Type} (I : Finset ι) (foreign : ι → HalfOpenLatticeBox 3)
    (foreignNormal : ι → Fin 3) (C late budget : ℕ)
    (hM : 0 < M) (hCount : I.card + bound ≤ budget)
    (hForeign : ∀ p ∈ I, ∀ j ≠ foreignNormal p,
      (foreign p).upper j - (foreign p).lower j ≤ ((C + M : ℕ) : ℤ))
    (hWide : ∀ p j, j ≠ H.normal p →
      (((2 * max C late + 2 * C + M) +
        endpointAvoidanceWidth budget M (late + C + M) : ℕ) : ℤ) ≤
        (H.box p).upper j - (H.box p).lower j) :
    ∃ offset : Fin H.count → Fin 3 → ℤ,
      (∀ p j, j ≠ H.normal p →
        (C : ℤ) ≤ offset p j ∧ (M : ℤ) ∣ offset p j ∧
        offset p j + 2 * (C : ℤ) + (M : ℤ) ≤ (H.box p).upper j - (H.box p).lower j) ∧
      ∀ (Q : Fin H.count → HalfOpenLatticeBox 3),
      (∀ p j, j ≠ H.normal p → (Q p).lower j = (H.box p).lower j + offset p j ∧
        (Q p).upper j - (Q p).lower j ≤ ((C + M : ℕ) : ℤ)) →
      (∀ p j, j ≠ H.normal p →
        (H.box p).lower j + (late : ℤ) ≤ (Q p).lower j ∧
        (Q p).upper j + (late : ℤ) ≤ (H.box p).upper j) ∧
      Pairwise (fun p q => (Q p).SeparatedBy (Q q) (late : ℤ)) ∧
      (∀ p q, q ∈ I → (Q p).SeparatedBy (foreign q) (late : ℤ)) := by sorry
