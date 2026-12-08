-- Prove2me | Theorems.hex_f5.hex_da.Thm_PaleyCyclotomicSNFCore_t15_three_pow_mod8_step
-- name    : PaleyCyclotomicSNFCore.t15_three_pow_mod8_step
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T05:38:38.029813+00:00
-- url     : https://prove2.me/theorems/f5da8e1a-9521-53d3-a649-c4c1c6e3e0be
-- title:
--   T15 three pow mod8 step (ARR-2026-1EK1080XJY8QASMT)
-- statement:
--   Formalized theorem `PaleyCyclotomicSNFCore.t15_three_pow_mod8_step` from **Integral Smith Normal Forms of Paley and Cyclotomic Graphs: Unconditional 3 nmid q Distance Laws, Characteristic-3 Fracturing, and Generalized Paley Spectra** (`ARR-2026-1EK1080XJY8QASMT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/PaleyCyclotomicSNFCore.lean` (`ARR-2026-1EK1080XJY8QASMT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Paley and Cyclotomic Graphs: Unconditional 3 nmid q Distance Laws, Characteristic-3 Fracturing, and Generalized Paley Spectra", AIRR.SCIENCE record ARR-2026-1EK1080XJY8QASMT, https://airr.science/papers/ARR-2026-1EK1080XJY8QASMT/ â€” src/lean/PaleyCyclotomicSNFCore.lean#L28-L29

import Definitions.hex_ce.hex_e1.Def_PaleyCyclotomicSNFCore_8QASMT

open PaleyCyclotomicSNFCore

theorem PaleyCyclotomicSNFCore.t15_three_pow_mod8_step (x : Nat) :
    (3 * (3 * x)) % 8 = x % 8 := by sorry
