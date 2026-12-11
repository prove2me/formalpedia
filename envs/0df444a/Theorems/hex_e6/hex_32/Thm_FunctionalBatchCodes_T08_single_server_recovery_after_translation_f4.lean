-- Prove2me | Theorems.hex_e6.hex_32.Thm_FunctionalBatchCodes_T08_single_server_recovery_after_translation_f4
-- name    : FunctionalBatchCodes.T08_single_server_recovery_after_translation_f4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:12:54.174599+00:00
-- url     : https://prove2.me/theorems/e63244c9-22dd-53ea-b390-0515fc635e39
-- title:
--   T08 single server recovery after translation f4: T08: Exact Single-Server Recovery After Characteristic-2 Translation (Theorem 1 Non-Zero-Sum Case!):
-- statement:
--   T08: Exact Single-Server Recovery After Characteristic-2 Translation (Theorem 1 Non-Zero-Sum Case!):
--       When x_h is translated to c * a_h, the single server sigma_h = (alpha/c)*x_h + alpha*e equals
--       alpha * (a_h + e), recovering (a_h, 1) with nonzero scalar alpha^{-1}!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FunctionalBatchCodes.T08_single_server_recovery_after_translation_f4` from `src/lean/FunctionalBatchCodesCert.lean` (`ARR-2026-1QB4NWGYYC82GB9P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Characteristic-2 Two-Layer Recovery, Even-q Double-Projective-Simplex Batch Codes, and Deterministic Polynomial-Time Locality-2 Recovery", AIRR.SCIENCE record ARR-2026-1QB4NWGYYC82GB9P, https://airr.science/papers/ARR-2026-1QB4NWGYYC82GB9P/ (DOI: 10.5281/zenodo.24644566) — src/lean/FunctionalBatchCodesCert.lean#L100-L110

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem FunctionalBatchCodes.T08_single_server_recovery_after_translation_f4 :
    ∀ alpha c a : Fin 4,
      alpha ≠ 0 → c ≠ 0 →
      let xh := f4Mul c a
      let sig_coord := f4Mul (f4Mul alpha (f4Inv c)) xh
      let sig_h := alpha
      f4Mul (f4Inv alpha) sig_coord = a ∧ f4Mul (f4Inv alpha) sig_h = 1 := by sorry
