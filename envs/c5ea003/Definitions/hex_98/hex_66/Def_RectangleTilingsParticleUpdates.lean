-- Prove2me | Definitions.hex_98.hex_66.Def_RectangleTilingsParticleUpdates
-- name    : RectangleTilingsParticleUpdates
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:53:07.772477+00:00
-- url     : https://prove2.me/theorems/98664d1f-4479-5a83-9fea-e82f65da1d85
-- title:
--   RectangleTilingsParticleUpdates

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
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry

/-!
# Literal positive particle update blocks in dimension three

The transverse baseline may be thickened, while the upward height increment
is the original normal side. The reverse residue relation uses the positive
remaining part of a complete period. Both blocks tile by the recorded original
type. Charge identities are proved in the period quotient, separately from
the existence of their actual tilings.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings.ParticleUpdates

open scoped BigOperators



def prismSide (i : Fin 3) (R : Box 3) (a L : ℕ) : Fin 3 → ℕ :=
  fun j => if j = i then L else a * (R j : ℕ)

def prism (i : Fin 3) (R : Box 3) (a : ℕ) (v : Site 3) (L : ℕ) : HalfOpenLatticeBox 3 :=
  runGeometryBox v (prismSide i R a L)

@[simp] theorem prism_normal_width (i : Fin 3) (R : Box 3) (a : ℕ) (v : Site 3) (L : ℕ) :
    (prism i R a v L).upper i - (prism i R a v L).lower i = (L : ℤ) := by
  simp [prism, runGeometryBox, prismSide]

theorem prism_transverse_width (i : Fin 3) (R : Box 3) (a : ℕ) (v : Site 3) (L : ℕ)
    (j : Fin 3) (hji : j ≠ i) :
    (prism i R a v L).upper j - (prism i R a v L).lower j = ((a * (R j : ℕ) : ℕ) : ℤ) := by
  simp [prism, runGeometryBox, prismSide, hji]

theorem prism_ordered (i : Fin 3) (R : Box 3) (a : ℕ) (v : Site 3) (L : ℕ) :
    ∀ j, (prism i R a v L).lower j ≤ (prism i R a v L).upper j := by
  intro j
  change v j ≤ v j + ((prismSide i R a L j : ℕ) : ℤ)
  exact le_add_of_nonneg_right (Int.natCast_nonneg _)

/-- The partition uses a single original type, with literal anchors and
the exact normal interval retained. -/
theorem exists_prism_original_grid {P : Finset (Box 3)} (i : Fin 3) (R : ↥P)
    (a : ℕ) (v : Site 3) (L : ℕ) (hL : (R.val i : ℕ) ∣ L) :
    ∃ T : Finset (AnchoredBox P), (∀ B ∈ T, B.tile = R) ∧
      (T : Set (AnchoredBox P)).PairwiseDisjoint AnchoredBox.finsetCells ∧
      T.biUnion AnchoredBox.finsetCells = (prism i R.val a v L).finsetCells := by
  apply exists_multipleGridTiling _ R (prism_ordered i R.val a v L)
  intro j
  by_cases hji : j = i
  · subst j
    rw [prism_normal_width]
    exact_mod_cast hL
  · rw [prism_transverse_width i R.val a v L j hji]
    exact_mod_cast dvd_mul_left (R.val j : ℕ) a

theorem prism_positive {P : Finset (Box 3)} (i : Fin 3) (R : ↥P)
    (a : ℕ) (v : Site 3) (L : ℕ) (hL : (R.val i : ℕ) ∣ L) :
    FiniteRegionTiling P (prism i R.val a v L).finsetCells := by
  obtain ⟨T, _, hd, hc⟩ := exists_prism_original_grid i R a v L hL
  exact ⟨T, hd, hc⟩



theorem reverse_length_dvd (M n : ℕ) (hdiv : n ∣ M) : n ∣ M - n :=
  Nat.dvd_sub_self_right.mpr (Or.inl hdiv)



































theorem baseline_side_phase (M : ℕ+) (a n : ℕ) (ha : Nat.ModEq (M : ℕ) a 1) :
    Nat.ModEq (M : ℕ) (a * n) n := by
  simpa only [one_mul] using ha.mul (Nat.ModEq.refl n)













end ContinuousRectangleTilings.ParticleUpdates


