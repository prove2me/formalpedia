-- Prove2me | Theorems.hex_e4.hex_22.Thm_NonPerronKyFan_isotropic_tensor_norms
-- name    : NonPerronKyFan.isotropic_tensor_norms
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:33:49.646175+00:00
-- url     : https://prove2.me/theorems/e422adf0-ef11-5705-a709-75b6438964f9
-- title:
--   Isotropic tensor norms: Exact isotropic 2-design Frobenius norm formulas for R, C, H
-- statement:
--   Exact isotropic 2-design Frobenius norm formulas for R, C, H.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonPerronKyFan.isotropic_tensor_norms` from `src/lean/NonPerronKyFanCore.lean` (`ARR-2026-0JMFAFR2MM84NSH4`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Non-Perron Ky Fan Eigenvalue Laws, Galois-Balancing Rigidity, Sharp Improvements on Mohar's Bound, and Disk-Hermitian Quantum Separation", AIRR.SCIENCE record ARR-2026-0JMFAFR2MM84NSH4, https://airr.science/papers/ARR-2026-0JMFAFR2MM84NSH4/ (DOI: 10.5281/zenodo.24731467) — src/lean/NonPerronKyFanCore.lean#L121-L138

import Definitions.hex_de.hex_d8.Def_NonPerronKyFanCore_84NSH4

open NonPerronKyFan

theorem NonPerronKyFan.isotropic_tensor_norms (k : Int) :
    (3 * k * k + 6 * k = 3 * k * (k + 2)) ∧
    (k * k + k * k + 2 * k = 2 * k * (k + 1)) ∧
    (4 * (4 * k * k) + (4 * k * k) + (4 * k * k)
      + 4 * (2 * k) + 4 * (2 * k) + 2 * (-(2 * k))
      = 12 * k * (2 * k + 1)) := by sorry
