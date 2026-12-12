-- Prove2me | Theorems.hex_e8.hex_75.Thm_ShiftedSemigroupCore_pow_sub_one_bernoulli
-- name    : ShiftedSemigroupCore.pow_sub_one_bernoulli
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T07:51:25.251758+00:00
-- url     : https://prove2.me/theorems/e875708f-9352-51c0-a475-db02e117dc18
-- title:
--   Pow sub one bernoulli: Bernoulli lower bound in integer form: `d ^ k ≤ (d - 1) ^ k + k * d ^ (k - 1)` for `k ≥ 1, d ≥ 1`
-- statement:
--   Bernoulli lower bound in integer form: `d ^ k ≤ (d - 1) ^ k + k * d ^ (k - 1)` for `k ≥ 1, d ≥ 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShiftedSemigroupCore.pow_sub_one_bernoulli` from `src/lean/ShiftedSemigroupCore.lean` (`ARR-2026-5G15HR2KWY9RP8T2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Asymptotic Cohen-Macaulay Type Explosion, Sharp Four-Generator Bounds, and Base-d Hypercube Monomial Curves for Shifted Numerical Semigroups", AIRR.SCIENCE record ARR-2026-5G15HR2KWY9RP8T2, https://airr.science/papers/ARR-2026-5G15HR2KWY9RP8T2/ (DOI: 10.5281/zenodo.24641636) — src/lean/ShiftedSemigroupCore.lean#L756-L789

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem ShiftedSemigroupCore.pow_sub_one_bernoulli (d : Nat) (hd : 1 ≤ d) : ∀ k : Nat, 1 ≤ k →
    d ^ k ≤ (d - 1) ^ k + k * d ^ (k - 1) := by sorry
