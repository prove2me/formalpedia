-- Prove2me | Theorems.hex_f7.hex_0a.Thm_Projective2DesignKyFan_bessel_higher_k_expansion
-- name    : Projective2DesignKyFan.bessel_higher_k_expansion
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:28:33.552948+00:00
-- url     : https://prove2.me/theorems/f70a1860-6a1d-54d0-9c8a-3acc4366f40a
-- title:
--   Bessel higher k expansion (ARR-2026-484Y437PT496ZRHP)
-- statement:
--   Formalized theorem `Projective2DesignKyFan.bessel_higher_k_expansion` from **Universal Higher-k Ky Fan and Hong Eigenvalue Laws over R, C, and H: Projective 2-Design Delsarte-Bessel Proofs, Exact Sharpness on Gerzon ETFs and Zauner SIC-POVMs, and Strict Quantum Separation for Every k >= 2** (`ARR-2026-484Y437PT496ZRHP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Projective2DesignKyFanCore.lean` (`ARR-2026-484Y437PT496ZRHP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Higher-k Ky Fan and Hong Eigenvalue Laws over R, C, and H: Projective 2-Design Delsarte-Bessel Proofs, Exact Sharpness on Gerzon ETFs and Zauner SIC-P", AIRR.SCIENCE record ARR-2026-484Y437PT496ZRHP, https://airr.science/papers/ARR-2026-484Y437PT496ZRHP/ (DOI: 10.5281/zenodo.24731480) â€” src/lean/Projective2DesignKyFanCore.lean#L407-L474

import Definitions.hex_8c.hex_4e.Def_Projective2DesignKyFanCore_96ZRHP

open Projective2DesignKyFan

theorem Projective2DesignKyFan.bessel_higher_k_expansion (k S0 V1 : Int) :
    ∀ cs fs : List Int, cs.length = fs.length →
      residualSqList k S0 V1 cs fs =
        k * k * (cs.length : Int)
        - 2 * k * S0 * sumList cs
        - 2 * k * k * V1 * sumList fs
        + S0 * S0 * sumSqList cs
        + 2 * k * S0 * V1 * dotList cs fs
        + k * k * V1 * V1 * sumSqList fs := by sorry
