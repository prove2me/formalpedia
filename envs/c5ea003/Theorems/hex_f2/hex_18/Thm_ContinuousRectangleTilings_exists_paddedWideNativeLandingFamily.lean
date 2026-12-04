-- Prove2me | Theorems.hex_f2.hex_18.Thm_ContinuousRectangleTilings_exists_paddedWideNativeLandingFamily
-- name    : ContinuousRectangleTilings.exists_paddedWideNativeLandingFamily
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:44:35.181481+00:00
-- url     : https://prove2.me/theorems/f2184e70-affc-5fb1-9118-ddcb8dee2b80
-- title:
--   Padded family of wide native landings
-- statement:
--   Choose a family of fixed-aperture bent exits with distinct coarse labels and admissible far phases. The selected spans and turns satisfy the oriented width inequalities for wide landings inside the padded native reach.
-- source:
--   Lean project Theorems/RectangleTilingsPaddedWideLandingBudget.lean, lines 23–100. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Actual width and reach budgets when both legs of the native path are widened. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem ContinuousRectangleTilings.exists_paddedWideNativeLandingFamily {I : Type} [Fintype I]
    (banned : Fin 3 → Finset ℤ) (T pad fat extra enlargement tagBound banBound : ℕ)
    (F : I → HalfOpenLatticeBox 3) (f L : I → Fin 3 → ℕ) (s : I → Fin 3 → Bool)
    (axis : I → Fin 3) (hT : 0 < T) (hI : Fintype.card I ≤ tagBound)
    (hBan : ∀ j, (banned j).card ≤ banBound) (hAxis : ∀ t, axis t ≠ 2)
    (hFit : ∀ t j, 14 * T + 3 * pad ≤ f t j)
    (hNest : ∀ t j, f t j ≤ L t j)
    (hExtra : paddedWideLandingBudget T enlargement fat tagBound banBound ≤ extra) :
    let wing := wideNativeGridWing T enlargement
    let cut (t : I) := ((openCornerReach (f t) (L t) (openCornerTurnAxis (axis t)) + fat + wing : ℕ) : ℤ)
    let J := Fin ((banBound + Fintype.card I + 1) * (8 * enlargement + 1) + Fintype.card I)
    ∃ (X : ∀ t, FixedApertureBentExit J banned T pad (wing + fat) fat extra
      (F t) (f t) (L t) (s t) (axis t) (cut t)) (coarse : I → Site 3),
      (∀ t j, j ≠ (2 : Fin 3) → (X t).far j = wideNativeFineLabel enlargement (coarse t j) ∧
        (X t).far j ∉ banned j) ∧
      (∀ j ≠ (2 : Fin 3), Function.Injective fun t => coarse t j) ∧
      (∀ t, cut t + ((X t).turn : ℤ) + 3 * (T : ℤ) ≤
        (openCornerReach (f t) (L t) (openCornerTurnAxis (axis t)) : ℤ) + extra) ∧
      ∀ t j, j ≠ (2 : Fin 3) →
        let r := (openCornerReach (f t) (L t) j : ℤ)
        let z := if j = axis t then r + ((X t).native.span : ℤ) else cut t + ((X t).turn : ℤ)
        r + (fat : ℤ) + wing ≤ z + (T : ℤ) ∧
          z + 2 * (T : ℤ) + wing + fat ≤ r + extra := by sorry
