-- Prove2me | Definitions.hex_4d.hex_1e.Def_RectangleTilingsMacroGrid
-- name    : RectangleTilingsMacroGrid
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:06:44.170068+00:00
-- url     : https://prove2.me/theorems/4d1e1fa7-783e-5427-b3fd-1ea62a472c69
-- title:
--   RectangleTilingsMacroGrid

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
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
import Definitions.hex_7e.hex_5b.Def_RectangleTilingsMacroWeights
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Exact periodic grid partitions and their signed all-phase covering

Integer Euclidean division supplies a unique grid cell and offset at every
lattice site. Every phase is an exact partition. Summing the fixed macro
coefficients over all phases therefore has pointwise multiplicity one.
No merging or fatness claim is made here.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

def boxCoordinateDivMod {d : ℕ} (R : Box d) (i : Fin d) :
    ℤ ≃ ℤ × Fin (R i : ℕ) := by
  letI : NeZero (R i : ℕ) := ⟨(R i).property.ne'⟩
  exact Int.divModEquiv (R i : ℕ)

/-- A phase translates the ordinary coordinatewise Euclidean grid. -/
def periodicGridEquiv {d : ℕ} (R : Box d) (phase : Offset R) :
    Site d ≃ Site d × Offset R where
  toFun u :=
    (fun i => (boxCoordinateDivMod R i (u i - offsetVector phase i)).1,
     fun i => (boxCoordinateDivMod R i (u i - offsetVector phase i)).2)
  invFun p := fun i => offsetVector phase i +
    (boxCoordinateDivMod R i).symm (p.1 i, p.2 i)
  left_inv u := by
    funext i
    exact (congrArg (offsetVector phase i + ·)
      ((boxCoordinateDivMod R i).symm_apply_apply (u i - offsetVector phase i))).trans
      (by omega)
  right_inv p := by
    apply Prod.ext
    · funext i
      dsimp
      rw [show offsetVector phase i +
        (boxCoordinateDivMod R i).symm (p.1 i, p.2 i) - offsetVector phase i =
        (boxCoordinateDivMod R i).symm (p.1 i, p.2 i) by omega]
      exact congrArg Prod.fst ((boxCoordinateDivMod R i).apply_symm_apply (p.1 i, p.2 i))
    · funext i
      dsimp
      rw [show offsetVector phase i +
        (boxCoordinateDivMod R i).symm (p.1 i, p.2 i) - offsetVector phase i =
        (boxCoordinateDivMod R i).symm (p.1 i, p.2 i) by omega]
      exact congrArg Prod.snd ((boxCoordinateDivMod R i).apply_symm_apply (p.1 i, p.2 i))

def periodicGridAnchor {d : ℕ} (R : Box d) (phase : Offset R) (k : Site d) : Site d :=
  fun i => offsetVector phase i + k i * (R i : ℤ)

theorem periodicGridEquiv_symm_apply {d : ℕ} (R : Box d) (phase : Offset R)
    (k : Site d) (o : Offset R) :
    (periodicGridEquiv R phase).symm (k, o) = periodicGridAnchor R phase k + offsetVector o := by
  funext i
  change offsetVector phase i + (k i * (R i : ℤ) + offsetVector o i) =
    (offsetVector phase i + k i * (R i : ℤ)) + offsetVector o i
  omega

/-- Unique grid-cell index and offset, giving an exact disjoint partition. -/
theorem periodicGrid_partition {d : ℕ} (R : Box d) (phase : Offset R) (u : Site d) :
    ∃! p : Site d × Offset R, u = periodicGridAnchor R phase p.1 + offsetVector p.2 := by
  refine ⟨periodicGridEquiv R phase u, ?_, ?_⟩
  · change u = periodicGridAnchor R phase (periodicGridEquiv R phase u).1 +
      offsetVector (periodicGridEquiv R phase u).2
    rw [← periodicGridEquiv_symm_apply]
    exact ((periodicGridEquiv R phase).symm_apply_apply u).symm
  · intro p hp
    apply (periodicGridEquiv R phase).symm.injective
    rw [periodicGridEquiv_symm_apply, ← hp]
    exact ((periodicGridEquiv R phase).symm_apply_apply u).symm











end ContinuousRectangleTilings


