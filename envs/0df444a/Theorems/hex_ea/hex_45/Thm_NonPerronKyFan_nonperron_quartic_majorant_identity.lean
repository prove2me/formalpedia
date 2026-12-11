-- Prove2me | Theorems.hex_ea.hex_45.Thm_NonPerronKyFan_nonperron_quartic_majorant_identity
-- name    : NonPerronKyFan.nonperron_quartic_majorant_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:33:38.20741+00:00
-- url     : https://prove2.me/theorems/ea453908-ca11-5164-8cf8-69635525f229
-- title:
--   Nonperron quartic majorant identity: Exact cleared-denominator quartic majorant factorization for every u, u0 in Int
-- statement:
--   Exact cleared-denominator quartic majorant factorization for every u, u0 in Int.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonPerronKyFan.nonperron_quartic_majorant_identity` from `src/lean/NonPerronKyFanCore.lean` (`ARR-2026-0JMFAFR2MM84NSH4`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Non-Perron Ky Fan Eigenvalue Laws, Galois-Balancing Rigidity, Sharp Improvements on Mohar's Bound, and Disk-Hermitian Quantum Separation", AIRR.SCIENCE record ARR-2026-0JMFAFR2MM84NSH4, https://airr.science/papers/ARR-2026-0JMFAFR2MM84NSH4/ (DOI: 10.5281/zenodo.24731467) — src/lean/NonPerronKyFanCore.lean#L26-L119

import Definitions.hex_de.hex_d8.Def_NonPerronKyFanCore_84NSH4

open NonPerronKyFan

theorem NonPerronKyFan.nonperron_quartic_majorant_identity (u u0 : Int) :
    (u0 * u0 * (1 + 2 * u0)
      + (1 + 2 * u0 + 3 * u0 * u0) * (u * u)
      - (u * u) * (u * u))
    - 2 * u0 * (1 + u0) * (1 + u0) * u
    = (1 - u) * (u - u0) * (u - u0) * (u + 1 + 2 * u0) := by sorry
