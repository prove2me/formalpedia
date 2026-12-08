-- Prove2me | Theorems.hex_dc.hex_ac.Thm_PaleyCyclotomicSNFCore_t04_p25_law
-- name    : PaleyCyclotomicSNFCore.t04_p25_law
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T05:31:27.275361+00:00
-- url     : https://prove2.me/theorems/dcac00a8-f9c8-5c20-91c5-df4180673d53
-- title:
--   T04 p25 law (ARR-2026-1EK1080XJY8QASMT)
-- statement:
--   Formalized theorem `PaleyCyclotomicSNFCore.t04_p25_law` from **Integral Smith Normal Forms of Paley and Cyclotomic Graphs: Unconditional 3 nmid q Distance Laws, Characteristic-3 Fracturing, and Generalized Paley Spectra** (`ARR-2026-1EK1080XJY8QASMT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/PaleyCyclotomicSNFCore.lean` (`ARR-2026-1EK1080XJY8QASMT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Paley and Cyclotomic Graphs: Unconditional 3 nmid q Distance Laws, Characteristic-3 Fracturing, and Generalized Paley Spectra", AIRR.SCIENCE record ARR-2026-1EK1080XJY8QASMT, https://airr.science/papers/ARR-2026-1EK1080XJY8QASMT/ â€” src/lean/PaleyCyclotomicSNFCore.lean#L12-L12

import Definitions.hex_ce.hex_e1.Def_PaleyCyclotomicSNFCore_8QASMT

open PaleyCyclotomicSNFCore

theorem PaleyCyclotomicSNFCore.t04_p25_law : 12 + 12 + 1 = 25 ∧ paleyTq 25 = 4 ∧ paleyPer 25 = 36 := by sorry
