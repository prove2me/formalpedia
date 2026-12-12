-- Prove2me | Theorems.hex_e0.hex_d5.Thm_DrgCeilingBreakersTwistedGrassmann_steiner_parabola_low_r_saturation
-- name    : DrgCeilingBreakersTwistedGrassmann.steiner_parabola_low_r_saturation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:26:09.473124+00:00
-- url     : https://prove2.me/theorems/e0d523eb-ddeb-56e3-866e-5e4a8ec90c8f
-- title:
--   Steiner parabola low r saturation
-- statement:
--   ============================================================================ THEOREM 8: Steiner S(2, K, V) — Concave Parabola Low-r Regime (K+1 <= r <= K^2-2K+1) ============================================================================
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DrgCeilingBreakersTwistedGrassmann.steiner_parabola_low_r_saturation` from `lean/DrgCeilingBreakersTwistedGrassmann.lean` (`ARR-2026-7P63PBWP1H9E5S2S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking and Closing the Quantum Ricci Triangle Ceiling on Distance-Regular Graphs: The First c_2 >= 2 Counterexamples (Conway-Smith, Hall, and the Cameron SRG)", AIRR.SCIENCE record ARR-2026-7P63PBWP1H9E5S2S, https://airr.science/papers/ARR-2026-7P63PBWP1H9E5S2S/ — lean/DrgCeilingBreakersTwistedGrassmann.lean#L233-L288

import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S

open DrgCeilingBreakersTwistedGrassmann

theorem DrgCeilingBreakersTwistedGrassmann.steiner_parabola_low_r_saturation (K r v : Int)
    (hK : K ≥ 2) (hr_lo : r ≥ K + 1) (hr_hi : r ≤ K * K - 2 * K + 1) (hv : v > K * K) :
    let k := K * (r - 1)
    let lam := (r - 2) + (K - 1) * (K - 1)
    let mu := K * K
    2 * k * (mu - 2) + 4 * mu - lam * lam > 4 ∧
    parabolaMarginNum v k lam mu > 0 := by sorry
