-- Prove2me | Theorems.hex_db.hex_f0.Thm_SphereOddDegree_singularHomologyMap_eq_of_singularChainHomotopy
-- name    : SphereOddDegree.singularHomologyMap_eq_of_singularChainHomotopy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:52:12.089285+00:00
-- url     : https://prove2.me/theorems/dbf0d526-359a-4846-a057-d92e66c59c5c
-- title:
--   Sphere Odd Degree: singular Homology Map eq of singular Chain Homotopy
-- statement:
--   **Reduction lemma via the prism operator.**
--
--   If the singular chain maps induced by two continuous maps `f, g : X ⟶ Y` are
--   chain-homotopic, then the induced maps on the `n`-th integral singular homology
--   are equal.
--
--   The chain homotopy `H` is a *hypothesis*: this is the reusable step that turns the
--   required prism operator (`ContinuousMap.Homotopy → Homotopy (chain maps)`)
--   into homotopy invariance of singular homology, via `Homotopy.homologyMap_eq`. It
--   is therefore not a homotopy-invariance theorem on its own.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/HomotopyToChainHomotopy.lean#L39-L44
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/HomotopyToChainHomotopy.lean#L39-L44

import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Definitions.hex_87.hex_ff.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyToChainHomotopy
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.singularHomologyMap_eq_of_singularChainHomotopy
    {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : Homotopy (singularChainℤ.map f) (singularChainℤ.map g)) (n : ℕ) :
    (singularHomologyℤ n).map f = (singularHomologyℤ n).map g := by sorry
