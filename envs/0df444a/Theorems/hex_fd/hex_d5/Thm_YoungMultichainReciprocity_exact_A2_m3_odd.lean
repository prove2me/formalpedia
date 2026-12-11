-- Prove2me | Theorems.hex_fd.hex_d5.Thm_YoungMultichainReciprocity_exact_A2_m3_odd
-- name    : YoungMultichainReciprocity.exact_A2_m3_odd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T19:43:53.666818+00:00
-- url     : https://prove2.me/theorems/fdd501d8-de6e-5eb7-ac38-797efe5cc65d
-- title:
--   Exact A2 m3 odd: Theorem 4.6 (Exact All-n Closed-Form Quasipolynomial for A_{2,n}^(3), odd n = 2q + 1 >= 3):
-- statement:
--   Theorem 4.6 (Exact All-n Closed-Form Quasipolynomial for A_{2,n}^(3), odd n = 2q + 1 >= 3):
--       16 * (12 * C_{2, 2q+1}^(3)) = q * ((2q+1)^4 + 18*(2q+1)^3 + 128*(2q+1)^2 + 270*(2q+1) + 159),
--       confirming zero 1/n parity jump (beta_2^(3) = 18) and exact 1/n^2 jump (124/192 vs 128/192)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YoungMultichainReciprocity.exact_A2_m3_odd` from `lean/YoungMultichainReciprocitySharp.lean` (`ARR-2026-5FS49E2Y3J95XA84`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kreweras-LGV Determinantal Laplace Formula, Universal Staircase-Shift Reciprocity, Closed-Form Second-Order Asymptotics, and Exact k = 2 Parity-Pole Cancellatio", AIRR.SCIENCE record ARR-2026-5FS49E2Y3J95XA84, https://airr.science/papers/ARR-2026-5FS49E2Y3J95XA84/ (DOI: 10.5281/zenodo.24731685) — lean/YoungMultichainReciprocitySharp.lean#L844-L961

import Definitions.hex_d5.hex_85.Def_YoungMultichainReciprocitySharp_95XA84

open YoungMultichainReciprocity

theorem YoungMultichainReciprocity.exact_A2_m3_odd (q : Nat) :
    16 * twelveC2m3 (2 * (q : Int) + 1) q =
      (q : Int) * ((2 * (q : Int) + 1) ^ 4 + 18 * (2 * (q : Int) + 1) ^ 3 +
        128 * (2 * (q : Int) + 1) ^ 2 + 270 * (2 * (q : Int) + 1) + 159) := by sorry
