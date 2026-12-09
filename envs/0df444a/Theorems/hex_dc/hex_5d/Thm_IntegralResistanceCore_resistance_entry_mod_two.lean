-- Prove2me | Theorems.hex_dc.hex_5d.Thm_IntegralResistanceCore_resistance_entry_mod_two
-- name    : IntegralResistanceCore.resistance_entry_mod_two
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:10:35.77886+00:00
-- url     : https://prove2.me/theorems/dc5d212b-eebf-5493-b844-60e40c226b51
-- title:
--   Resistance entry mod two: 2. Parity identity for 2-forest entry Omega_{uv} = a_u + a_v - 2*a_{uv}:
-- statement:
--   2. Parity identity for 2-forest entry Omega_{uv} = a_u + a_v - 2*a_{uv}:
--       (a + b - 2*x) mod 2 = (a + b) mod 2 whenever 2*x <= a + b.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IntegralResistanceCore.resistance_entry_mod_two` from `src/lean/IntegralResistanceMatrixCore.lean` (`ARR-2026-345T4SPZAQ8ECBJF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral 2-Forest Resistance Matrices: Adjugate-Laplacian Gromov Congruence, Critical-Group Interlacing Duality, Exact F2-Rank {0, 2} Parity Dichotomy", AIRR.SCIENCE record ARR-2026-345T4SPZAQ8ECBJF, https://airr.science/papers/ARR-2026-345T4SPZAQ8ECBJF/ â€” src/lean/IntegralResistanceMatrixCore.lean#L44-L48

import Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF

open IntegralResistanceCore

theorem IntegralResistanceCore.resistance_entry_mod_two (a b x : Nat) (h : 2 * x ≤ a + b) :
    (a + b - 2 * x) % 2 = (a + b) % 2 := by sorry
