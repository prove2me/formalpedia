-- Prove2me | Theorems.hex_4f.hex_ff.Thm_ContinuousRectangleTilings_stretchedGuardedShell_inverse
-- name    : ContinuousRectangleTilings.stretchedGuardedShell_inverse
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T04:22:50.896109+00:00
-- url     : https://prove2.me/theorems/4fff5c17-3ede-5b53-9f67-485218654e1c
-- title:
--   Stretching a guarded shell with exact orthant charges
-- statement:
--   A positive tiling of a compact shell between two four-dimensional boxes becomes a partition by stretched original carriers under a strictly increasing, charge-admissible mesh. With the guarded-cut, phase and width assumptions, each carrier preserves its type and divisibility, and the shell’s charge in each orthant is the negative of the enclosed box’s charge.
-- source:
--   Lean project Theorems/RectangleTilingsCompactPacketReduction.lean, lines 429–539. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, What has to be balanced (lines 141–168).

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
import Definitions.hex_eb.hex_fc.Def_RectangleTilingsCompactPacketReduction
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Exact compact-packet reduction

A compact carrier may be enlarged on a missed cut's own side. The
guard keeps exact orthant charges, including at literal boundary contact.
-/

set_option autoImplicit false
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped BigOperators











namespace ContinuousRectangleTilings.HalfOpenLatticeBox











end ContinuousRectangleTilings.HalfOpenLatticeBox

theorem ContinuousRectangleTilings.stretchedGuardedShell_inverse {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M : ℕ) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) (a : ℤ)
    (C₀ W₀ : HalfOpenLatticeBox 4) (hNest : C₀.IsNestedIn W₀)
    (j : Fin 4) (hj : ¬ C₀.CrossesZero j)
    (hPhase : ∀ i ≠ j, if C₀.CrossesZero i then
      (M : ℤ) ∣ W₀.lower i ∧ (M : ℤ) ∣ W₀.upper i else (M : ℤ) ∣ W₀.upper i - W₀.lower i)
    (φ : Fin 4 → ℤ → ℤ) (hMod : ∀ i, AdmissibleChargeMesh M (φ i))
    (hMono : ∀ i, StrictMono (φ i)) (hWide : ∀ i t, a ≤ φ i (t + 1) - φ i t)
    (hCross : ∀ i, (stretchedLatticeBox φ C₀).CrossesZero i ↔ C₀.CrossesZero i)
    (hZero : ∀ i, C₀.CrossesZero i → φ i 0 = 0)
    (hGuard : (stretchedLatticeBox φ C₀).GuardsMissedCuts (stretchedLatticeBox φ W₀))
    (hFat : ∀ i t, W₀.lower i ≤ t → t ≤ W₀.upper i → φ i t ≠ 0 → a ≤ |φ i t|)
    (hTile : FiniteRegionTiling P (W₀.finsetCells \ C₀.finsetCells)) :
    let C := stretchedLatticeBox φ C₀
    let W := stretchedLatticeBox φ W₀
    ∃ T : Finset (AnchoredBox P),
      let B := fun D : AnchoredBox P => stretchedLatticeBox φ D.latticeBounds
      T.card ≤ W₀.finsetCells.card ∧
      (T : Set (AnchoredBox P)).PairwiseDisjoint (fun D => (B D).finsetCells) ∧
      T.biUnion (fun D => (B D).finsetCells) = W.finsetCells \ C.finsetCells ∧
      (∀ D ∈ T, (B D).IsNestedIn W ∧ ¬ (B D).CrossesZero j ∧
        ∀ i, a ≤ (B D).upper i - (B D).lower i ∧
          ((D.tile.val i : ℤ) ∣ (B D).upper i - (B D).lower i) ∧
          ((B D).lower i ≠ 0 → a ≤ |(B D).lower i|) ∧
          ((B D).upper i ≠ 0 → a ≤ |(B D).upper i|)) ∧
      ∀ σ, (∑ D ∈ T, orthantFragmentCharge P (B D).finsetCells σ) =
        -orthantFragmentCharge P C.finsetCells σ := by sorry
