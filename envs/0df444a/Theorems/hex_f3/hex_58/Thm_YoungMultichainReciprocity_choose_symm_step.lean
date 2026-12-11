-- Prove2me | Theorems.hex_f3.hex_58.Thm_YoungMultichainReciprocity_choose_symm_step
-- name    : YoungMultichainReciprocity.choose_symm_step
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T19:43:59.55934+00:00
-- url     : https://prove2.me/theorems/f3583706-48c9-5d54-a7d7-fd007502cfc8
-- title:
--   Choose symm step (ARR-2026-5FS49E2Y3J95XA84)
-- statement:
--   Formalized theorem `YoungMultichainReciprocity.choose_symm_step` from **Kreweras-LGV Determinantal Laplace Formula, Universal Staircase-Shift Reciprocity, Closed-Form Second-Order Asymptotics, and Exact k = 2 Parity-Pole Cancellation for Multichains in Young's Lattice** (`ARR-2026-5FS49E2Y3J95XA84`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/YoungMultichainReciprocitySharp.lean` (`ARR-2026-5FS49E2Y3J95XA84`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kreweras-LGV Determinantal Laplace Formula, Universal Staircase-Shift Reciprocity, Closed-Form Second-Order Asymptotics, and Exact k = 2 Parity-Pole Cancellatio", AIRR.SCIENCE record ARR-2026-5FS49E2Y3J95XA84, https://airr.science/papers/ARR-2026-5FS49E2Y3J95XA84/ (DOI: 10.5281/zenodo.24731685) — lean/YoungMultichainReciprocitySharp.lean#L65-L95

import Definitions.hex_d5.hex_85.Def_YoungMultichainReciprocitySharp_95XA84

open YoungMultichainReciprocity

theorem YoungMultichainReciprocity.choose_symm_step (n k : Nat) (hk : k ≤ n) :
    (n - k) * choose n k = (k + 1) * choose n (k + 1) := by sorry
