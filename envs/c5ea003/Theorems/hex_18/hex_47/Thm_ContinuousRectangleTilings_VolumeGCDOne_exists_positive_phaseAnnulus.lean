-- Prove2me | Theorems.hex_18.hex_47.Thm_ContinuousRectangleTilings_VolumeGCDOne_exists_positive_phaseAnnulus
-- name    : ContinuousRectangleTilings.VolumeGCDOne.exists_positive_phaseAnnulus
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T03:35:42.335681+00:00
-- url     : https://prove2.me/theorems/18474678-06bb-5ac9-bbf0-9f25f2d053d2
-- title:
--   Positive phase annulus around a centered tile carrier
-- statement:
--   A centered box whose side lengths fit one original prototile grid admits a bounded positive phase annulus. The outer box has period-aligned ends, and the shell charge is the negative of the carrier's orthant fragment charge.
-- source:
--   Lean project Theorems/RectangleTilingsPositiveAnnulus.lean, lines 69–170. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, What has to be balanced (lines 141–167), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Positive phase annuli with bounded collars

Round up the carrier widths on its original tile grid. Round the two
outer endpoint distances up on the common phase grid, with clearance for
the normal-band filler. Both successive shells then tile positively.
-/

set_option autoImplicit false

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.VolumeGCDOne.exists_positive_phaseAnnulus {d : ℕ} {P : Finset (Box d)}
    (hV : VolumeGCDOne P) (M : ℕ) (hMpos : 0 < M)
    (hM : ∀ R : ↥P, ∀ i, (R.val i : ℕ) ∣ M) :
    ∃ cutoff : ℕ, ∀ (C : HalfOpenLatticeBox d) (R : ↥P),
      (∀ i, C.lower i ≤ 0 ∧ 0 ≤ C.upper i) →
      (∀ i, (R.val i : ℤ) ∣ C.upper i - C.lower i) →
      ∃ (A : HalfOpenLatticeBox d) (negative positive : Fin d → ℕ),
        let W := phaseOuterBox M negative positive
        A.lower = C.lower ∧ C.IsNestedIn A ∧ A.IsNestedIn W ∧
        (∀ i, (M : ℤ) ∣ A.upper i - A.lower i) ∧
        (∀ i, (cutoff : ℤ) ≤ A.lower i - W.lower i ∧ (cutoff : ℤ) ≤ W.upper i - A.upper i) ∧
        (∀ i, C.lower i - W.lower i < (cutoff : ℤ) + (M : ℤ) ∧
          W.upper i - C.upper i < (cutoff : ℤ) + 2 * (M : ℤ)) ∧
        FiniteRegionTiling P (W.finsetCells \ C.finsetCells) ∧
        orthantFragmentCharge P (W.finsetCells \ C.finsetCells) = -orthantFragmentCharge P C.finsetCells := by sorry
