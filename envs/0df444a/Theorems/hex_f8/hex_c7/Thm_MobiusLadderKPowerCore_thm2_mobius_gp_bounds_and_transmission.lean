-- Prove2me | Theorems.hex_f8.hex_c7.Thm_MobiusLadderKPowerCore_thm2_mobius_gp_bounds_and_transmission
-- name    : MobiusLadderKPowerCore.thm2_mobius_gp_bounds_and_transmission
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T13:22:27.50625+00:00
-- url     : https://prove2.me/theorems/f8c763a0-df95-5852-9265-380572943aae
-- title:
--   Thm2 mobius gp bounds and transmission: THEOREM 2 (Universal Non-Complete Layer-Cake Bounds & Perron Oddness Core):
-- statement:
--   THEOREM 2 (Universal Non-Complete Layer-Cake Bounds & Perron Oddness Core):
--       For every k >= 1 and n >= k + 2, with L = (n - 2 + k) / (2 * k) and M = 2 * L * k + 1:
--         (1) L >= 1,
--         (2) 3 <= M <= 2 * n - 3 and M is odd,
--         (3) Both classical k = 1 Perron eigenvalues lambda_0(2m, 1) and lambda_0(2m+1, 1)
--             are unconditionally odd.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MobiusLadderKPowerCore.thm2_mobius_gp_bounds_and_transmission` from `src/lean/MobiusLadderKPowerCore.lean` (`ARR-2026-3FRAF1JZN79X0TCH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distance Spectrum, Universal Graham-Pollak Impossibility, Pell-Lucas Smith Normal Form, and 2-Adic Cyclotomic Pseudodeterminant Laws of Generalized k-Powe", AIRR.SCIENCE record ARR-2026-3FRAF1JZN79X0TCH, https://airr.science/papers/ARR-2026-3FRAF1JZN79X0TCH/ â€” src/lean/MobiusLadderKPowerCore.lean#L352-L380

import Definitions.hex_72.hex_2f.Def_MobiusLadderKPowerCore_9X0TCH

open MobiusLadderKPowerCore MobiusLadderKPowerCore.Mat2

theorem MobiusLadderKPowerCore.thm2_mobius_gp_bounds_and_transmission (n k : Nat) (hk : 1 ≤ k) (hn : k + 2 ≤ n) :
    let L := (n - 2 + k) / (2 * k)
    let M := 2 * L * k + 1
    1 ≤ L ∧ 3 ≤ M ∧ M ≤ 2 * n - 3 ∧ M % 2 = 1 ∧
    (∀ m : Nat, (2 * (m * m) + 2 * m - 1 : Int) % 2 = 1 ∧
                (2 * (m * m) + 4 * m + 1 : Int) % 2 = 1) := by sorry
