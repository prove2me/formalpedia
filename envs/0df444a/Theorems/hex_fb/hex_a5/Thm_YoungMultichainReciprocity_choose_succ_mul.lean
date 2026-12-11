-- Prove2me | Theorems.hex_fb.hex_a5.Thm_YoungMultichainReciprocity_choose_succ_mul
-- name    : YoungMultichainReciprocity.choose_succ_mul
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T19:43:39.251949+00:00
-- url     : https://prove2.me/theorems/fba5b062-043e-5acd-9fa0-4eae81375af2
-- title:
--   Choose succ mul (ARR-2026-5FS49E2Y3J95XA84)
-- statement:
--   Formalized theorem `YoungMultichainReciprocity.choose_succ_mul` from **Kreweras-LGV Determinantal Laplace Formula, Universal Staircase-Shift Reciprocity, Closed-Form Second-Order Asymptotics, and Exact k = 2 Parity-Pole Cancellation for Multichains in Young's Lattice** (`ARR-2026-5FS49E2Y3J95XA84`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/YoungMultichainReciprocitySharp.lean` (`ARR-2026-5FS49E2Y3J95XA84`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kreweras-LGV Determinantal Laplace Formula, Universal Staircase-Shift Reciprocity, Closed-Form Second-Order Asymptotics, and Exact k = 2 Parity-Pole Cancellatio", AIRR.SCIENCE record ARR-2026-5FS49E2Y3J95XA84, https://airr.science/papers/ARR-2026-5FS49E2Y3J95XA84/ (DOI: 10.5281/zenodo.24731685) — lean/YoungMultichainReciprocitySharp.lean#L35-L63

import Definitions.hex_d5.hex_85.Def_YoungMultichainReciprocitySharp_95XA84

open YoungMultichainReciprocity

theorem YoungMultichainReciprocity.choose_succ_mul (n k : Nat) :
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by sorry
