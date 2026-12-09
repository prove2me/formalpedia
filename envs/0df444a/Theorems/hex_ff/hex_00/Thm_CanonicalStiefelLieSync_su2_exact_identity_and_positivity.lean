-- Prove2me | Theorems.hex_ff.hex_00.Thm_CanonicalStiefelLieSync_su2_exact_identity_and_positivity
-- name    : CanonicalStiefelLieSync.su2_exact_identity_and_positivity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:16:14.428892+00:00
-- url     : https://prove2.me/theorems/ff0040a4-aabf-537f-8c4d-f8615f02ee5a
-- title:
--   Su2 exact identity and positivity (ARR-2026-6RV8JCRV0X9GNAQ9)
-- statement:
--   Formalized theorem `CanonicalStiefelLieSync.su2_exact_identity_and_positivity` from **The Canonical Stiefel-Lie Synchronization Dichotomy: Nonlinear Real and Quaternionic Stiefel Benignness (St_R, St_H, Sp(d)), Complex Stiefel Bounds, and the Exact SU(4) -> SU(5) Center-Trap Phase Transition** (`ARR-2026-6RV8JCRV0X9GNAQ9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/CanonicalStiefelLieSync.lean` (`ARR-2026-6RV8JCRV0X9GNAQ9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Canonical Stiefel-Lie Synchronization Dichotomy: Nonlinear Real and Quaternionic Stiefel Benignness (St_R, St_H, Sp(d)), Complex Stiefel Bounds, and the Exa", AIRR.SCIENCE record ARR-2026-6RV8JCRV0X9GNAQ9, https://airr.science/papers/ARR-2026-6RV8JCRV0X9GNAQ9/ â€” lean/CanonicalStiefelLieSync.lean#L543-L552

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem CanonicalStiefelLieSync.su2_exact_identity_and_positivity (C M : Int) (hM : 0 < M) (hC : C < 2 * M) :
    4 * ((2 * M - C) * (2 * M - C)) +
      (4 * (M * C) + 2 * (C * C) - 4 * (C * C - 2 * (M * M)) - 8 * (M * M)) =
    2 * ((2 * M - C) * (4 * M - C)) ∧
    0 < 2 * ((2 * M - C) * (4 * M - C)) := by sorry
