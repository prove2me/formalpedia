-- Prove2me | Theorems.hex_f3.hex_43.Thm_SphereOddDegree_oddMap_degreePos_odd_final
-- name    : SphereOddDegree.oddMap_degreePos_odd_final
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:35:54.083174+00:00
-- url     : https://prove2.me/theorems/f343f6fc-1b56-5057-9f39-f26f0f2c6e8d
-- title:
--   Sphere Odd Degree: odd Map degree Pos odd final
-- statement:
--   **Final odd-map degree theorem through a positive orientation.**
--
--   This is `oddMap_degree_odd_final` with the free `e : SphereTopHomologyIso n`
--   argument replaced by a bundled positive orientation `o : SphereOrientationPos`
--   together with `hn : 1 ≤ n`. Given the two remaining named topological inputs
--
--   * `hcmp : ModTwoTopClassComparison (o.iso n hn)` — a self-map fixing a nonzero top
--    `F₂`-class has odd integer degree;
--   * `htop : OddMapFixesTopClass n` — an odd self-map fixes a nonzero top `F₂`-class,
--
--   every odd self-map `f` of `Sⁿ` (`n ≥ 1`) has **odd** `degreePos`. For `1 ≤ n`
--   the statement no longer carries a free `SphereTopHomologyIso n`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreePositiveIntegration.lean#L133-L137
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreePositiveIntegration.lean#L133-L137

import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Definitions.hex_a2.hex_20.Def_NRR_OddSphereDegree_AlgebraicTopology_DegreeHomotopyInvariance
import Definitions.hex_b3.hex_8d.Def_NRR_OddSphereDegree_DegreePositiveIntegration
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.oddMap_degreePos_odd_final (o : SphereOrientationPos) {n : ℕ} (hn : 1 ≤ n)
    (hcmp : ModTwoTopClassComparison (o.iso n hn)) (htop : OddMapFixesTopClass n)
    (f : C(Sphere n, Sphere n)) (hf : IsOddMap f) :
    Odd (degreePos o hn f) := by sorry
