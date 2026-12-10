-- Prove2me | Theorems.hex_e5.hex_c3.Thm_NeighbourlySimplicesUniqueness_k8_r_le_2_dichotomy
-- name    : NeighbourlySimplicesUniqueness.k8_r_le_2_dichotomy
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:34:24.315139+00:00
-- url     : https://prove2.me/theorems/e5c33a94-9dc8-5cfa-b3c0-14a60be58e08
-- title:
--   K8 r le 2 dichotomy: **Theorem 5(a) (Sharp `k = 8` Dichotomy — Penalized Theorem B Forces `r in {1, 2}`):**
-- statement:
--   **Theorem 5(a) (Sharp `k = 8` Dichotomy — Penalized Theorem B Forces `r in {1, 2}`):**
--       At `k = 8` (`g_8 = 192`, `Delta = 64`), `r >= 1`, `r2 + 1 <= r`, and penalized Theorem B
--       `190 * (78 * r - 46 * r2) <= 190 * 128 + 156` unconditionally force `r <= 2`
--       (so `(r, r2) in {(1, 0), (2, 0), (2, 1)}`)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NeighbourlySimplicesUniqueness.k8_r_le_2_dichotomy` from `lean/NeighbourlySimplicesUniqueness.lean` (`ARR-2026-5K2FZXY7FQ8VG84X`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Uniqueness of Extremal Neighbourly Codes G_k (2 <= k <= 7), Unconditional Simplex and Based-Family Bounds (S_4 <= 23, b_4 <= 11), Sharp k = 8 Dich", AIRR.SCIENCE record ARR-2026-5K2FZXY7FQ8VG84X, https://airr.science/papers/ARR-2026-5K2FZXY7FQ8VG84X/ (DOI: 10.5281/zenodo.24731706) — lean/NeighbourlySimplicesUniqueness.lean#L132-L143

theorem NeighbourlySimplicesUniqueness.k8_r_le_2_dichotomy (r r2 : Nat) (hr : r ≥ 1) (hr2 : r2 + 1 ≤ r)
    (hfin : 190 * (78 * r - 46 * r2) ≤ 190 * 128 + 156) :
    (r = 1 ∧ r2 = 0) ∨ (r = 2 ∧ r2 = 0) ∨ (r = 2 ∧ r2 = 1) := by sorry
