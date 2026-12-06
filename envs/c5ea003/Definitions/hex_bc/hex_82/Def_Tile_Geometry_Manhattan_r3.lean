-- Prove2me | Definitions.hex_bc.hex_82.Def_Tile_Geometry_Manhattan_r3
-- name    : Tile_Geometry_Manhattan_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-15T18:30:13.170662+00:00
-- url     : https://prove2.me/theorems/bc82e01d-230f-4d11-baab-4c01eed39747
-- title:
--   Tile.Geometry.Manhattan
-- statement:
--   Module `Tile.Geometry.Manhattan` of the tile formalization, verbatim at repository commit `93b58c9d`, with project imports pointing at the sibling definition bundles and diagnostic commands removed. Republished under a new name because platform definitions are immutable and this module's text, or the text of something it imports, changed with the seed-interface repair (ERRATA F5: the seedBond field is deleted; the seed is indexed by its own boundary pattern).
-- source:
--   https://github.com/xiangyazi24/tile/blob/93b58c9d3cf643f7be65e6ca45b598d258fd5ec5/Tile/Geometry/Manhattan.lean

import Definitions.hex_be.hex_0a.Def_Tile_Geometry_Grid_r3
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Int.Lemmas

/-!
# Manhattan distance

The paper states grid adjacency as `‖p-q‖ = 1` on the integer lattice. The
primitive `Adjacent` relation exposes the signed coordinate step needed by
later face arguments; this module proves that it has exactly the paper's L1
meaning.
-/

namespace Tile
namespace Geometry

/-- The L1 distance between two integer-lattice positions. -/
def manhattanDist {d : ℕ} (p q : Position d) : ℕ :=
  ∑ i, (q i - p i).natAbs

/-- A signed coordinate step has L1 length one. This is the forward half of
the paper's norm characterization of a grid edge. -/
theorem Adjacent.manhattanDist_eq_one {d : ℕ} {p q : Position d}
    (h : Adjacent p q) : manhattanDist p q = 1 := by
  rcases h with ⟨e, rfl⟩
  classical
  unfold manhattanDist
  simp only [Position.translate_apply, add_sub_cancel_right, Direction.step]
  rw [Finset.sum_eq_single e.axis]
  · cases e.sign <;> simp [AxisSign.coefficient]
  · intro i _ hne
    simp [Pi.single_eq_of_ne hne]
  · simp

/-- L1 distance one determines one nonzero coordinate and hence a signed axis
step. This is the reverse half of the paper's grid-edge characterization. -/
theorem adjacent_of_manhattanDist_eq_one {d : ℕ} {p q : Position d}
    (h : manhattanDist p q = 1) : Adjacent p q := by
  classical
  let weights : Fin d →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (q i - p i).natAbs)
  have hsum : weights.sum (fun _ n => n) = 1 := by
    rw [Finsupp.equivFunOnFinite_symm_sum]
    exact h
  obtain ⟨axis, hweights⟩ := (Finsupp.sum_eq_one_iff weights).mp hsum
  have hweight (i : Fin d) :
      (q i - p i).natAbs = Finsupp.single axis 1 i := by
    have hi := congrArg (fun w : Fin d →₀ ℕ => w i) hweights
    simpa [weights] using hi
  have haxis : (q axis - p axis).natAbs = 1 := by
    simpa using hweight axis
  obtain hpositive | hnegative := Int.natAbs_eq_iff.mp haxis
  · refine ⟨⟨axis, AxisSign.positive⟩, ?_⟩
    ext i
    by_cases hi : i = axis
    · subst i
      simp [Position.translate, Direction.step, AxisSign.coefficient]
      omega
    · have hzeroNat : (q i - p i).natAbs = 0 := by
        simpa [Finsupp.single_eq_of_ne hi] using hweight i
      have hzero : q i - p i = 0 := Int.natAbs_eq_zero.mp hzeroNat
      simp [Position.translate, Direction.step, AxisSign.coefficient,
        Pi.single_eq_of_ne hi]
      omega
  · refine ⟨⟨axis, AxisSign.negative⟩, ?_⟩
    ext i
    by_cases hi : i = axis
    · subst i
      simp [Position.translate, Direction.step, AxisSign.coefficient]
      omega
    · have hzeroNat : (q i - p i).natAbs = 0 := by
        simpa [Finsupp.single_eq_of_ne hi] using hweight i
      have hzero : q i - p i = 0 := Int.natAbs_eq_zero.mp hzeroNat
      simp [Position.translate, Direction.step, AxisSign.coefficient,
        Pi.single_eq_of_ne hi]
      omega

/-- The primitive signed-step relation is definitionally convenient but
semantically identical to the norm-one definition printed in the paper. -/
theorem adjacent_iff_manhattanDist_eq_one {d : ℕ} (p q : Position d) :
    Adjacent p q ↔ manhattanDist p q = 1 :=
  ⟨Adjacent.manhattanDist_eq_one, adjacent_of_manhattanDist_eq_one⟩

end Geometry
end Tile


