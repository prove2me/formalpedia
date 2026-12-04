-- Prove2me | Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
-- name    : RectangleTilingsPhaseInversion
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:24:51.255626+00:00
-- url     : https://prove2.me/theorems/79ebb667-f439-5c78-a587-9a71e8e20b04
-- title:
--   RectangleTilingsPhaseInversion

import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges

/-!
# Exact phase-annulus inversion of fragment charges

The outer phase box has M-divisible half-lengths, so every orthant piece
has an explicit original-tile grid tiling. Its annulus therefore has exactly
the negative of the inner region's complete fragment vector. Positive
annulus tilings also inherit the geometric reduction in the number of cuts.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

/-- The orthant convention assigns points on a cut plane to its positive side. -/
def InCoordinateOrthant {d : ℕ} (σ : Fin d → Bool) (u : Site d) : Prop :=
  ∀ i, if σ i then 0 ≤ u i else u i < 0

instance {d : ℕ} (σ : Fin d → Bool) : DecidablePred (InCoordinateOrthant σ) :=
  fun u => inferInstanceAs (Decidable (∀ i : Fin d, if σ i then 0 ≤ u i else u i < 0))

/-- All exact orthant fragment charges, including fragments of arbitrary finite regions. -/
def orthantFragmentCharge {d : ℕ} (P : Finset (Box d)) (region : Finset (Site d))
    (σ : Fin d → Bool) : RectangleChargeRing P := by
  classical
  exact finiteRegionCharge P (region.filter (InCoordinateOrthant σ))

/-- A box whose negative and positive half-lengths are M-multiples. -/
def phaseOuterBox {d : ℕ} (M : ℕ) (negative positive : Fin d → ℕ) : HalfOpenLatticeBox d :=
  ⟨fun i => -((M * negative i : ℕ) : ℤ), fun i => ((M * positive i : ℕ) : ℤ)⟩

def phaseOrthantBox {d : ℕ} (M : ℕ) (negative positive : Fin d → ℕ)
    (σ : Fin d → Bool) : HalfOpenLatticeBox d :=
  ⟨fun i => if σ i then 0 else -((M * negative i : ℕ) : ℤ),
    fun i => if σ i then ((M * positive i : ℕ) : ℤ) else 0⟩







theorem finiteRegionCharge_sdiff_of_subset {d : ℕ} (P : Finset (Box d))
    (A B : Finset (Site d)) (hBA : B ⊆ A) :
    finiteRegionCharge P (A \ B) = finiteRegionCharge P A - finiteRegionCharge P B := by
  have hdisj : Disjoint (A \ B) B := Finset.disjoint_left.mpr
    (fun u hu huB => (Finset.mem_sdiff.mp hu).2 huB)
  have h := finiteRegionCharge_union P (A \ B) B hdisj
  rw [Finset.sdiff_union_of_subset hBA] at h
  exact eq_sub_iff_add_eq.mpr h.symm











/-- The half-open bounds of a literal translated palette tile. -/
def AnchoredBox.latticeBounds {d : ℕ} {P : Finset (Box d)} (B : AnchoredBox P) :
    HalfOpenLatticeBox d :=
  ⟨B.anchor, fun i => B.anchor i + ((B.tile.val i : ℕ) : ℤ)⟩

theorem AnchoredBox.latticeBounds_cells {d : ℕ} {P : Finset (Box d)} (B : AnchoredBox P) :
    B.latticeBounds.cells = B.cells := by
  ext u
  exact (B.mem_cells_iff_bounds u).symm



end ContinuousRectangleTilings


