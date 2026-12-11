-- Prove2me | Theorems.hex_e2.hex_a0.Thm_HigherDimSparseRulers_bernstein3_ge_min
-- name    : HigherDimSparseRulers.bernstein3_ge_min
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:38:59.208468+00:00
-- url     : https://prove2.me/theorems/e2a0e281-0877-553d-9789-0bf89340dddd
-- title:
--   Bernstein3 ge min: Any degree-3 polynomial on `[0, 1]` whose 4 Bernstein coefficients satisfy `b0, b1, b2, b3 ≥ M`
-- statement:
--   Any degree-3 polynomial on `[0, 1]` whose 4 Bernstein coefficients satisfy `b0, b1, b2, b3 ≥ M`
--   is `≥ M` at every rational point `p / q ∈ [0, 1]`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HigherDimSparseRulers.bernstein3_ge_min` from `src/lean/HigherDimSparseRulers.lean` (`ARR-2026-4XQ0BJWKA39NQRY9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Higher-Dimensional Restricted Sparse Rulers: Exact Asymptotic Scaling, Strict Non-Tensorizability, Spectral Barriers, and Unrestricted Difference Bases", AIRR.SCIENCE record ARR-2026-4XQ0BJWKA39NQRY9, https://airr.science/papers/ARR-2026-4XQ0BJWKA39NQRY9/ — src/lean/HigherDimSparseRulers.lean#L355-L380

import Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
open HigherDimSparseRulers

theorem HigherDimSparseRulers.bernstein3_ge_min (q p b0 b1 b2 b3 M : Nat) (hp : p ≤ q)
    (h0 : M ≤ b0) (h1 : M ≤ b1) (h2 : M ≤ b2) (h3 : M ≤ b3) :
    q * q * q * M ≤
      (q - p) * (q - p) * (q - p) * b0 +
      3 * p * (q - p) * (q - p) * b1 +
      3 * p * p * (q - p) * b2 +
      p * p * p * b3 := by sorry
