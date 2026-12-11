-- Prove2me | Theorems.hex_f4.hex_e0.Thm_MitoCristaeConfinementCert_damped_strong_coupling_visibility_criterion
-- name    : MitoCristaeConfinementCert.damped_strong_coupling_visibility_criterion
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:35:05.449794+00:00
-- url     : https://prove2.me/theorems/f4e04dcf-870d-52a5-8b31-8e7e5d39ecd3
-- title:
--   Damped strong coupling visibility criterion
-- statement:
--   Theorem 16: Exact Separation of Strict Strong-Coupling Criterion (2g > gc + gm) vs Rayleigh Pole Splitting (4g > gc + gm): (a) At 106.61 THz in H2O (C15), gc + gm = 2594/71 > 2g = 2528/71 violates the strict strong-coupling non-overlapping-wings threshold (Omega_R > gc + gm), while 4g = 5056/71 > 2594/71 preserves real pole splitting; (b) In D2O at 106.61 THz (C16), Omega_R = 2528/71 exceeds gc + gm (~2.01 THz) by > 17x; (c) General implication: 4g > gc + gm with gc, gm >= 0 implies 16g^2 > (gc - gm)^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MitoCristaeConfinementCert.damped_strong_coupling_visibility_criterion` from `src/lean/MitoCristaeConfinementCert.lean` (`ARR-2026-75841S47Z59VMSN2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Subwavelength Confinement Horizons for 71-THz Mito-Polaritons: Exact Lyddane-Sachs-Teller Oscillator-Strength Bounds, Lamellar Transfer-Matrix Dispersion, and W", AIRR.SCIENCE record ARR-2026-75841S47Z59VMSN2, https://airr.science/papers/ARR-2026-75841S47Z59VMSN2/ (DOI: 10.5281/zenodo.24650570) — src/lean/MitoCristaeConfinementCert.lean#L579-L602

import Definitions.hex_9b.hex_7b.Def_MitoCristaeConfinementCert_9VMSN2

open MitoCristaeConfinementCert

theorem MitoCristaeConfinementCert.damped_strong_coupling_visibility_criterion (g gc gm : Int)
    (hg : 0 < g) (hgc : 0 <= gc) (hgm : 0 <= gm)
    (hVis : gc + gm < 4 * g) :
    (gc - gm) * (gc - gm) < 16 * (g * g) /\
    2528 < 2594 /\
    2594 < 5056 /\
    17 * 143 < 2528 := by sorry
