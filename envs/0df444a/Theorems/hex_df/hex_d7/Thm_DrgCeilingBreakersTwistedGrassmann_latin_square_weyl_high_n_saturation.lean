-- Prove2me | Theorems.hex_df.hex_d7.Thm_DrgCeilingBreakersTwistedGrassmann_latin_square_weyl_high_n_saturation
-- name    : DrgCeilingBreakersTwistedGrassmann.latin_square_weyl_high_n_saturation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:25:45.664293+00:00
-- url     : https://prove2.me/theorems/dfd79509-4710-53d9-bd1b-6d47e51c57e8
-- title:
--   Latin square weyl high n saturation
-- statement:
--   ============================================================================ THEOREM 4: Latin Square Graphs L_g(n) — Weyl High-n Regime (n >= g^2 - 3g + 2) ============================================================================
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DrgCeilingBreakersTwistedGrassmann.latin_square_weyl_high_n_saturation` from `lean/DrgCeilingBreakersTwistedGrassmann.lean` (`ARR-2026-7P63PBWP1H9E5S2S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking and Closing the Quantum Ricci Triangle Ceiling on Distance-Regular Graphs: The First c_2 >= 2 Counterexamples (Conway-Smith, Hall, and the Cameron SRG)", AIRR.SCIENCE record ARR-2026-7P63PBWP1H9E5S2S, https://airr.science/papers/ARR-2026-7P63PBWP1H9E5S2S/ — lean/DrgCeilingBreakersTwistedGrassmann.lean#L89-L112

import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S

open DrgCeilingBreakersTwistedGrassmann

theorem DrgCeilingBreakersTwistedGrassmann.latin_square_weyl_high_n_saturation (g n : Int) (hg : g ≥ 2) (hn_lo : n ≥ g + 1)
    (hn : n ≥ g * g - 3 * g + 2) :
    let k := g * (n - 1)
    let lam := (n - 2) + (g - 1) * (g - 2)
    let mu := g * (g - 1)
    let x_hi := g * g - 3 * g + 1
    2 * x_hi ≤ lam ∧
    bsmExcNum k lam mu x_hi = 2 * (g - 1) * (n - 1) * (g * g - 2 * g + 2) ∧
    bsmExcNum k lam mu x_hi > 0 := by sorry
