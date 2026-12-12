-- Prove2me | Theorems.hex_fe.hex_6a.Thm_TrifferentV2_exact_small_blocklength_trifferent_bounds
-- name    : TrifferentV2.exact_small_blocklength_trifferent_bounds
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:27:43.80972+00:00
-- url     : https://prove2.me/theorems/fe6af00d-a21c-553e-be9d-6e630c73906e
-- title:
--   Exact small blocklength trifferent bounds: **Theorem 12** (Exact Determination of `T(1) = 3`, `T(2) = 4`, `T(3) = 6`, `T(4) = 9`)
-- statement:
--   **Theorem 12** (Exact Determination of `T(1) = 3`, `T(2) = 4`, `T(3) = 6`, `T(4) = 9`).
--       Every optimal size for `n ∈ {1, 2, 3, 4}` is matched from below by an explicit
--       verified code and from above by the universal upper bounds of Theorems 6–7.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TrifferentV2.exact_small_blocklength_trifferent_bounds` from `src/lean/TrifferentV2.lean` (`ARR-2026-2CVQQQDQ0N9S3TDX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Trifferent Coding Theory, Exact Binary-Box Double-Counting, F_9 / AGL(1,9) Sharp 2-Transitivity, and Exact-Integer Artanh Enclosures in Standalone Lea", AIRR.SCIENCE record ARR-2026-2CVQQQDQ0N9S3TDX, https://airr.science/papers/ARR-2026-2CVQQQDQ0N9S3TDX/ (DOI: 10.5281/zenodo.24648119) — src/lean/TrifferentV2.lean#L942-L973

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX

open TrifferentV2 TrifferentV2.F9

theorem TrifferentV2.exact_small_blocklength_trifferent_bounds :
    (IsTrifferentCode 1 triffCode1 ∧ triffCode1.length = 3 ∧
      ∀ C, IsTrifferentCode 1 C → C.length ≤ 3) ∧
    (IsTrifferentCode 2 triffCode2 ∧ triffCode2.length = 4 ∧
      ∀ C, IsTrifferentCode 2 C → C.length ≤ 4) ∧
    (IsTrifferentCode 3 triffCode3 ∧ triffCode3.length = 6 ∧
      ∀ C, IsTrifferentCode 3 C → C.length ≤ 6) ∧
    (IsTrifferentCode 4 tetracode ∧ tetracode.length = 9 ∧
      ∀ C, IsTrifferentCode 4 C → C.length ≤ 9) := by sorry
