-- Prove2me | Theorems.hex_fe.hex_12.Thm_ContinuousRectangleTilings_VolumeGCDOne_exists_bounded_fat_phaseAnnulus
-- name    : ContinuousRectangleTilings.VolumeGCDOne.exists_bounded_fat_phaseAnnulus
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T03:51:58.359665+00:00
-- url     : https://prove2.me/theorems/fe126d4e-0d82-5a9f-b033-045b77b57647
-- title:
--   A bounded positive inverse around a carrier crossing every cut
-- statement:
--   For a palette with volume gcd one and a positive common period, a carrier sufficiently wide on both sides of every coordinate cut and divisible by a palette box admits a bounded annular enlargement. Disjoint palette-divisible boxes fill the annulus, each missing a cut and meeting the prescribed width and endpoint bounds, and the annulus negates the carrier's charge in each orthant.
-- source:
--   Lean project Theorems/RectangleTilingsFatAnnulus.lean, lines 78–229. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, charge and face-fragment placement (lines 141–192).

import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_b5.hex_c0.Def_RectangleTilingsExactStretching
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Bounded positive inverse at a full junction

A finite original-tile annulus around the compressed carrier stretches to
a bounded number of fat carriers. Each carrier still tiles by its original
type, and the enlarged outer phase box has zero charge in each orthant.
-/

set_option autoImplicit false

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped BigOperators

theorem ContinuousRectangleTilings.VolumeGCDOne.exists_bounded_fat_phaseAnnulus {d : ℕ} {P : Finset (Box d)}
    (hV : VolumeGCDOne P) (M : ℕ) (hM : 0 < M)
    (hMtile : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M)
    (a : ℤ) (ha : 0 < a) (haM : Int.ModEq (M : ℤ) a 1) :
    ∃ (bound : ℕ) (collar : ℤ), ∀ (C : HalfOpenLatticeBox d) (R : ↥P),
      (∀ i, a * (1 + (M : ℤ)) ≤ -C.lower i ∧ a * (1 + (M : ℤ)) ≤ C.upper i) →
      (∀ i, (R.val i : ℤ) ∣ C.upper i - C.lower i) →
      ∃ (W : HalfOpenLatticeBox d) (T : Finset (AnchoredBox P)) (B : AnchoredBox P → HalfOpenLatticeBox d),
        C.IsNestedIn W ∧ (∀ i, C.lower i - W.lower i < collar ∧ W.upper i - C.upper i < collar) ∧
        T.card ≤ bound ∧
        (T : Set (AnchoredBox P)).PairwiseDisjoint (fun A => (B A).finsetCells) ∧
        T.biUnion (fun A => (B A).finsetCells) = W.finsetCells \ C.finsetCells ∧
        (∀ A ∈ T, (∀ i, a ≤ (B A).upper i - (B A).lower i ∧
          ((A.tile.val i : ℤ) ∣ (B A).upper i - (B A).lower i) ∧
          ((B A).lower i ≠ 0 → a ≤ |(B A).lower i|) ∧
          ((B A).upper i ≠ 0 → a ≤ |(B A).upper i|)) ∧
          ¬ ∀ i, (B A).lower i ≤ 0 ∧ 0 < (B A).upper i) ∧
        (∀ σ, (∑ A ∈ T, orthantFragmentCharge P (B A).finsetCells σ) =
          -orthantFragmentCharge P C.finsetCells σ) := by sorry
