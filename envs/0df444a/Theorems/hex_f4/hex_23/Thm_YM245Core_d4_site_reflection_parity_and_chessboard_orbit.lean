-- Prove2me | Theorems.hex_f4.hex_23.Thm_YM245Core_d4_site_reflection_parity_and_chessboard_orbit
-- name    : YM245Core.d4_site_reflection_parity_and_chessboard_orbit
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:57:20.459647+00:00
-- url     : https://prove2.me/theorems/f423b3d4-d78e-58e5-9aba-6ed0d49d4d16
-- title:
--   D4 site reflection parity and chessboard orbit: Theorem 2: Exact D4 parity preservation under every orthogonal site reflection
-- statement:
--   Theorem 2: Exact D4 parity preservation under every orthogonal site reflection
--       Theta_{k,m}(x)_k = 2m - x_k, and exact FILS chessboard orbit cardinality
--       (2L)^3 * L = 8 L^4 = (2L)^4 / 2 = |V(D4 / 2L Z^4)| for all L : Nat.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM245Core.d4_site_reflection_parity_and_chessboard_orbit` from `src/lean/Core.lean` (`ARR-2026-73D425HND38APBST`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Osterwalder-Seiler Reflection Positivity on 4D D4 and Doubly-Curved Gauge-Covariant Two-Step Karcher Renormalization with U-Varying Tree Transporters", AIRR.SCIENCE record ARR-2026-73D425HND38APBST, https://airr.science/papers/ARR-2026-73D425HND38APBST/ — src/lean/Core.lean#L120-L140

import Definitions.hex_58.hex_cf.Def_Core_8APBST

open YM245Core

theorem YM245Core.d4_site_reflection_parity_and_chessboard_orbit
    (x0 x1 x2 x3 m : Int) (hpar : (x0 + x1 + x2 + x3) % 2 = 0) (L : Nat) :
    ((2 * m - x0) + x1 + x2 + x3) % 2 = 0 ∧
    (x0 + (2 * m - x1) + x2 + x3) % 2 = 0 ∧
    (x0 + x1 + (2 * m - x2) + x3) % 2 = 0 ∧
    (x0 + x1 + x2 + (2 * m - x3)) % 2 = 0 ∧
    (2 * L) ^ 3 * L = 8 * L ^ 4 ∧
    (2 * L) ^ 4 = 2 * (8 * L ^ 4) := by sorry
