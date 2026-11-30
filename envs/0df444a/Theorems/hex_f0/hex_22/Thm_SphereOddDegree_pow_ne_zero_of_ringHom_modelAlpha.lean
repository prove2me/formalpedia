-- Prove2me | Theorems.hex_f0.hex_22.Thm_SphereOddDegree_pow_ne_zero_of_ringHom_modelAlpha
-- name    : SphereOddDegree.pow_ne_zero_of_ringHom_modelAlpha
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:01:42.968722+00:00
-- url     : https://prove2.me/theorems/f022ce7a-eb5d-5333-8498-19a608a2a4fa
-- title:
--   Sphere Odd Degree: pow ne zero of ring Hom model Alpha
-- statement:
--   **Conditional sub-truncation nonvanishing.** If a ring homomorphism `Φ` from a
--   commutative ring `R` to the model `F₂[α]/(αⁿ⁺¹)` carries `a : R` to the model
--   generator `modelAlpha n`, then `aᵏ ≠ 0` for every `k ≤ n`. (No injectivity of `Φ`
--   is needed: the image `Φ(aᵏ) = αᵏ` is already nonzero.)
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnTopClassAlphaPower.lean#L89-L94
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnTopClassAlphaPower.lean#L89-L94

import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.pow_ne_zero_of_ringHom_modelAlpha {R : Type*} [CommRing R] {n : ℕ}
    (Φ : R →+* RPnCohomologyRingModel n) {a : R} (ha : Φ a = modelAlpha n)
    {k : ℕ} (hk : k ≤ n) : a ^ k ≠ 0 := by sorry
