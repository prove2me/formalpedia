-- Prove2me | Theorems.hex_f1.hex_e7.Thm_Projective2DesignKyFan_projective_delsarte_quartic_identity
-- name    : Projective2DesignKyFan.projective_delsarte_quartic_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:27:50.01869+00:00
-- url     : https://prove2.me/theorems/f1e72ac8-9fca-500b-8f20-ca357577cb6d
-- title:
--   Projective delsarte quartic identity: Exact cleared-denominator quartic majorant identity:
-- statement:
--   Exact cleared-denominator quartic majorant identity:
--       Q_{F,k}(u^2) - u = (1 - u) * (u - u0)^2 * (u + 1 + 2*u0) / (2 * u0 * (1 + u0)^2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Projective2DesignKyFan.projective_delsarte_quartic_identity` from `src/lean/Projective2DesignKyFanCore.lean` (`ARR-2026-484Y437PT496ZRHP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Higher-k Ky Fan and Hong Eigenvalue Laws over R, C, and H: Projective 2-Design Delsarte-Bessel Proofs, Exact Sharpness on Gerzon ETFs and Zauner SIC-P", AIRR.SCIENCE record ARR-2026-484Y437PT496ZRHP, https://airr.science/papers/ARR-2026-484Y437PT496ZRHP/ (DOI: 10.5281/zenodo.24731480) â€” src/lean/Projective2DesignKyFanCore.lean#L25-L127

import Definitions.hex_8c.hex_4e.Def_Projective2DesignKyFanCore_96ZRHP

open Projective2DesignKyFan

theorem Projective2DesignKyFan.projective_delsarte_quartic_identity (u u0 : Int) :
    (u0 * u0 * (1 + 2 * u0)
      + (1 + 2 * u0 + 3 * u0 * u0) * (u * u)
      - u * u * u * u)
      - (2 * u0 * (1 + u0) * (1 + u0)) * u
    = (1 - u) * (u - u0) * (u - u0) * (u + 1 + 2 * u0) := by sorry
