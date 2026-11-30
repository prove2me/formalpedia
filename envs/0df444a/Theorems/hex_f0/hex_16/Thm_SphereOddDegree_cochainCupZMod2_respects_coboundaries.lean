-- Prove2me | Theorems.hex_f0.hex_16.Thm_SphereOddDegree_cochainCupZMod2_respects_coboundaries
-- name    : SphereOddDegree.cochainCupZMod2_respects_coboundaries
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:50:50.229135+00:00
-- url     : https://prove2.me/theorems/f016dd3a-3598-5646-a62e-91f10cf276fd
-- title:
--   Sphere Odd Degree: cochain Cup ZMod2 respects coboundaries
-- statement:
--   **The cup product respects coboundaries in the left factor.** If `ψ` is a
--   cocycle, then changing the left factor by a coboundary `δη` changes the cup
--   product by the coboundary `cast (δ(η ⌣ ψ))`:
--
--   ```text
--   (φ + δη) ⌣ ψ = φ ⌣ ψ + cast (δ(η ⌣ ψ)).
--   ```
--
--   Thus cohomologous left factors yield cohomologous cups: the cup product descends
--   to cohomology classes in the left variable.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CochainCupLeibniz.lean#L163-L172
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CochainCupLeibniz.lean#L163-L172

import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
import Theorems.hex_b4.hex_87.Thm_SphereOddDegree_AlexanderWhitney_aw_degree_left_succ

set_option autoImplicit true
open CategoryTheory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.cochainCupZMod2_respects_coboundaries {X : TopCat.{0}} (p q : ℕ)
    (φ : singularCochainGroup (ZMod 2) X (p + 1))
    (η : singularCochainGroup (ZMod 2) X p)
    (ψ : singularCochainGroup (ZMod 2) X q)
    (hψ : cochainCoboundary (ZMod 2) X q ψ = 0) :
    cochainCup (p + 1) q (φ + cochainCoboundary (ZMod 2) X p η) ψ
      = cochainCup (p + 1) q φ ψ
        + cochainCast (aw_degree_left_succ p q).symm
            (cochainCoboundary (ZMod 2) X (p + q) (cochainCup p q η ψ)) := by sorry
