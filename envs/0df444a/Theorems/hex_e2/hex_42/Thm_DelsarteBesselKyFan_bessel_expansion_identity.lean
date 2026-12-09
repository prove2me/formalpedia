-- Prove2me | Theorems.hex_e2.hex_42.Thm_DelsarteBesselKyFan_bessel_expansion_identity
-- name    : DelsarteBesselKyFan.bessel_expansion_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T13:18:23.9189+00:00
-- url     : https://prove2.me/theorems/e24205a3-2259-5c58-9be3-66ed1a07e0d9
-- title:
--   Bessel expansion identity: Theorem 4 (Exact Zero-Division Bessel Expansion Identity):
-- statement:
--   Theorem 4 (Exact Zero-Division Bessel Expansion Identity):
--   For any list `xs = [(c_u, y_u)]` and any scalars `W, S0, S1`:
--     `Σ (W - S0*c_u - S1*y_u)^2 = W^2*n - 2*W*S0*(Σ c_u) - 2*W*S1*(Σ y_u)
--                                  + S0^2*(Σ c_u^2) + 2*S0*S1*(Σ c_u*y_u) + S1^2*(Σ y_u^2)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DelsarteBesselKyFan.bessel_expansion_identity` from `src/lean/DelsarteBesselKyFanCore.lean` (`ARR-2026-7BEZVJMZVH9X9RAH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real, Complex, and Quaternionic Ky Fan Adjacency Laws: Delsarte-Bessel Proofs of (4/3)n - 2 and ((1+sqrt(3))/2)n - 2, SIC-POVM Rigidity, and Higher-k Quan", AIRR.SCIENCE record ARR-2026-7BEZVJMZVH9X9RAH, https://airr.science/papers/ARR-2026-7BEZVJMZVH9X9RAH/ (DOI: 10.5281/zenodo.24731517) â€” src/lean/DelsarteBesselKyFanCore.lean#L213-L271

import Definitions.hex_09.hex_db.Def_DelsarteBesselKyFanCore_9X9RAH

open DelsarteBesselKyFan

theorem DelsarteBesselKyFan.bessel_expansion_identity (W S0 S1 : Int) :
    ∀ xs : List (Int × Int),
      besselResidual W S0 S1 xs =
        W * W * lenPairs xs - 2 * W * S0 * sumC xs - 2 * W * S1 * sumY xs +
        S0 * S0 * sumC2 xs + 2 * S0 * S1 * sumCY xs + S1 * S1 * sumY2 xs := by sorry
