-- Prove2me | Theorems.hex_e7.hex_07.Thm_SignedBrouwerCore_taylor_unitary_params
-- name    : SignedBrouwerCore.taylor_unitary_params
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T04:36:32.242856+00:00
-- url     : https://prove2.me/theorems/e7074527-a493-5fbd-b19c-5c2d9fcf1c9f
-- title:
--   Taylor unitary params: Taylor unitary regular two-graph exact vertex/multiplicity/trace identities (Theorem 1.3):
-- statement:
--   Taylor unitary regular two-graph exact vertex/multiplicity/trace identities (Theorem 1.3):
--       For any q >= 1, with n = q^3 + 1, r = q^2 - q + 1, k = q * r:
--       (1) k + r = n,
--       (2) trace(S) = r * q^2 - k * q = 0,
--       (3) trace(S^2) = r * q^4 + k * q^2 = n * (n - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedBrouwerCore.taylor_unitary_params` from `src/lean/SignedBrouwerExactExponentCore.lean` (`ARR-2026-3HT44ESVZY95ABR7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact k^(4/3) Signed Brouwer Excess: Universal Projection Bounds and Sharp Taylor Unitary Two-Graph Constructions", AIRR.SCIENCE record ARR-2026-3HT44ESVZY95ABR7, https://airr.science/papers/ARR-2026-3HT44ESVZY95ABR7/ (DOI: 10.5281/zenodo.24731498) â€” src/lean/SignedBrouwerExactExponentCore.lean#L120-L164

import Definitions.hex_c2.hex_ce.Def_SignedBrouwerExactExponentCore_95ABR7

open SignedBrouwerCore

theorem SignedBrouwerCore.taylor_unitary_params (q : Nat) :
    let r := q * q - q + 1
    let k := q * r
    let n := q * q * q + 1
    k + r = n ∧
    r * (q * q) = k * q ∧
    r * (q * q * q * q) + k * (q * q) = n * (n - 1) := by sorry
