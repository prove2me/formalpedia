-- Prove2me | Theorems.hex_76.hex_d4.Thm_ContinuousRectangleTilings_exists_wideNativeFixedApertureBentExitFamily
-- name    : ContinuousRectangleTilings.exists_wideNativeFixedApertureBentExitFamily
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:28:47.226281+00:00
-- url     : https://prove2.me/theorems/76d481f8-2c22-582d-b06a-8441a04ea9f0
-- title:
--   Finite family of fixed-aperture exits on a common wide mesh
-- statement:
--   A finite family of native exit requests admits a simultaneous fixed-aperture choice with a common late mesh. In each of the two transverse indexing coordinates the coarse far labels are injective, and the corresponding fine labels avoid the prescribed finite sets.
-- source:
--   Lean project Theorems/RectangleTilingsWideNativeExitFamily.lean, lines 12–126. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Allocate a finite family of widened exits on distinct late comb labels. -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem ContinuousRectangleTilings.exists_wideNativeFixedApertureBentExitFamily {I : Type} [Fintype I]
    (banned : Fin 3 → Finset ℤ) (T pad minSpan turnMargin extra enlargement banBound : ℕ)
    (F : I → HalfOpenLatticeBox 3) (f L : I → Fin 3 → ℕ) (s : I → Fin 3 → Bool)
    (axis : I → Fin 3) (cut : I → ℤ)
    (hT : 0 < T) (hBanned : ∀ j, (banned j).card ≤ banBound)
    (hAxis : ∀ t, axis t ≠ 2)
    (hFit : ∀ t j, j ≠ axis t → openCornerNativeOffset T pad (axis t) j + 7 * T + pad ≤ f t j)
    (hCut : ∀ t, (f t (openCornerTurnAxis (axis t)) : ℤ) ≤ cut t)
    (hBudget : minSpan + (banBound + Fintype.card I + 1) *
      (4 * wideNativeGridScale T enlargement) + 3 * T ≤ extra) :
    let count := (banBound + Fintype.card I + 1) * (8 * enlargement + 1)
    let J := Fin (count + Fintype.card I)
    ∃ X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra (F t) (f t) (L t) (s t) (axis t) (cut t),
      ∃ coarse : I → Site 3,
        (∀ t j, j ≠ (2 : Fin 3) → (X t).far j = wideNativeFineLabel enlargement (coarse t j) ∧
          (X t).far j ∉ banned j) ∧
        ∀ j ≠ (2 : Fin 3), Function.Injective (fun t => coarse t j) := by sorry
