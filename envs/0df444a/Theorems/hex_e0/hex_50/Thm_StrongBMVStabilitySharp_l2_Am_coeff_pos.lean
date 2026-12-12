-- Prove2me | Theorems.hex_e0.hex_50.Thm_StrongBMVStabilitySharp_l2_Am_coeff_pos
-- name    : StrongBMVStabilitySharp.l2_Am_coeff_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:40:10.83063+00:00
-- url     : https://prove2.me/theorems/e0502ffa-8b06-5974-b200-515926943948
-- title:
--   L2 Am coeff pos: Strict positivity of a_{m, k} for ALL m >= 3 and 0 <= k <= m - 3 (via m = k + 3 + s, s >= 0)
-- statement:
--   Strict positivity of a_{m, k} for ALL m >= 3 and 0 <= k <= m - 3 (via m = k + 3 + s, s >= 0).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `StrongBMVStabilitySharp.l2_Am_coeff_pos` from `lean/StrongBMVStabilitySharp.lean` (`ARR-2026-33E6B3RX2W8ZYRMA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Strong-BMV Commutator Stability, Sharp Indefinite Parity Dichotomy, Exact Phase-Boundary Monotonicity, and All-m Higher-Order l = 2 Stability", AIRR.SCIENCE record ARR-2026-33E6B3RX2W8ZYRMA, https://airr.science/papers/ARR-2026-33E6B3RX2W8ZYRMA/ (DOI: 10.5281/zenodo.24731813) — lean/StrongBMVStabilitySharp.lean#L1123-L1159

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem StrongBMVStabilitySharp.l2_Am_coeff_pos (m k : Int) (hk : k ≥ 0) (hkm : k ≤ m - 3) :
    let s := m - 3 - k
    k * k - 10 * k * m + 9 * k + 10 * (m * m) - 30 * m + 20
      = k * k + 9 * k + 20 + 10 * (s * k) + 30 * s + 10 * (s * s) ∧
    aNum m k ≥ 120 := by sorry
