-- Prove2me | Theorems.hex_ef.hex_5c.Thm_SphereOddDegree_oddMap_degree_odd_of_cohomological_inputs
-- name    : SphereOddDegree.oddMap_degree_odd_of_cohomological_inputs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:15:55.115825+00:00
-- url     : https://prove2.me/theorems/ef5cccd4-7f59-547f-8f1d-221c7205d0c3
-- title:
--   Sphere Odd Degree: odd Map degree odd of cohomological inputs
-- statement:
--   **Conditional final odd-map degree theorem from the full cohomological
--   chain.** This is the assembled conditional version of
--
--   ```text
--   f odd ⇒ Odd (degree f),
--   ```
--
--   with the cohomological inputs as explicit hypotheses. Concretely:
--
--   * `alpha` — the degree-one class `α ∈ H¹(RPⁿ; F₂)`;
--   * `alphaPow` — the top class `αⁿ ∈ Hⁿ(RPⁿ; F₂)`;
--   * `hα_fixed` — `fbar^*(α) = α`, the action of the descended odd map on `α`;
--   * `hpow` — pullback preserves powers, `fbar^*(α)=α ⇒ fbar^*(αⁿ)=αⁿ`;
--   * `hne` — `proj^* αⁿ ≠ 0`, the nonvanishing of the top class on the sphere;
--   * `hcmp` — the top-class / degree comparison.
--
--   The internal step `fbar^*(αⁿ)=αⁿ ⇒ f^*(proj^* αⁿ)=proj^* αⁿ` follows from
--   `spherePullback_fixes_projPullback`, and the parity bridge yields the final oddness statement.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/FinalOddMapComparison.lean#L114-L124
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/FinalOddMapComparison.lean#L114-L124

import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.oddMap_degree_odd_of_cohomological_inputs {n : ℕ}
    (e : SphereTopHomologyIso n) (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (alpha : rpCohomology n 1) (alphaPow : rpCohomology n n)
    (hα_fixed : inducedOnRPPullback f hf 1 alpha = alpha)
    (hpow : inducedOnRPPullback f hf 1 alpha = alpha →
            inducedOnRPPullback f hf n alphaPow = alphaPow)
    (hne : projPullback n n alphaPow ≠ 0)
    (hcmp : spherePullback f n (projPullback n n alphaPow) = projPullback n n alphaPow →
            projPullback n n alphaPow ≠ 0 → (degreeOfIso e f : ZMod 2) = 1) :
    Odd (degreeOfIso e f) := by sorry
