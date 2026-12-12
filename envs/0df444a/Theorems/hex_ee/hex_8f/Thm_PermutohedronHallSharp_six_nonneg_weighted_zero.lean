-- Prove2me | Theorems.hex_ee.hex_8f.Thm_PermutohedronHallSharp_six_nonneg_weighted_zero
-- name    : PermutohedronHallSharp.six_nonneg_weighted_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:26:58.869541+00:00
-- url     : https://prove2.me/theorems/ee8f40cc-65d5-5bd5-a2fd-ef6a3cd62e46
-- title:
--   Six nonneg weighted zero: **Theorem 2(b) (Exact Complementary-Slackness Rigidity at `lambda = 75/104`):**
-- statement:
--   **Theorem 2(b) (Exact Complementary-Slackness Rigidity at `lambda = 75/104`):**
--       Because all five Farkas multipliers `(36, 24, 8, 6, 1)` are strictly positive,
--       ANY Case (a) rule of ANY support `S <= inf` attaining `104 * lamNum = 75 * lamDen`
--       is uniquely pinned at `k44 = 0`, `k11`, `k12`, `k13`, `k22`, and `Omega(2), Omega(3), Omega(4)`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PermutohedronHallSharp.six_nonneg_weighted_zero` from `lean/PermutohedronHallSharp.lean` (`ARR-2026-7BPERK0VQE8JCTNF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 21.65x Window Compression, Infinite-Support Farkas Rigidity and Mode-Gap Blowup, and Complete Normalized-Matching Dichotomy for the Face Lattice of the Pe", AIRR.SCIENCE record ARR-2026-7BPERK0VQE8JCTNF, https://airr.science/papers/ARR-2026-7BPERK0VQE8JCTNF/ (DOI: 10.5281/zenodo.24731785) — lean/PermutohedronHallSharp.lean#L199-L207

import Definitions.hex_71.hex_f8.Def_PermutohedronHallSharp_8JCTNF

open PermutohedronHallSharp

theorem PermutohedronHallSharp.six_nonneg_weighted_zero (a b c d e f : Int)
    (ha : a ≥ 0) (hb : b ≥ 0) (hc : c ≥ 0) (hd : d ≥ 0) (he : e ≥ 0) (hf : f ≥ 0)
    (hsum : 36 * a + 24 * b + 8 * c + 6 * d + e + 2 * f = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by sorry
