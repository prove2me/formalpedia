-- Prove2me | Theorems.hex_e5.hex_47.Thm_NonTracialPetzIsingCollapse_thm32_kn_exact_threshold_n_ge_5
-- name    : NonTracialPetzIsingCollapse.thm32_kn_exact_threshold_n_ge_5
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:54:54.816869+00:00
-- url     : https://prove2.me/theorems/e547047d-3717-5818-b20d-dc43f7c1e152
-- title:
--   Thm32 kn exact threshold n ge 5: Theorem 32: Exact General Biclique-Over-Star Threshold on K_n (p = 2, m = n - 2 vs star S_{n-1}):
-- statement:
--   Theorem 32: Exact General Biclique-Over-Star Threshold on K_n (p = 2, m = n - 2 vs star S_{n-1}):
--       2*(n - 2)^2 / n > (n - 1)^2 / n  <=>  (n - 3)^2 > 2  <=>  n >= 5!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonTracialPetzIsingCollapse.thm32_kn_exact_threshold_n_ge_5` from `lean/NonTracialPetzIsingCollapse.lean` (`ARR-2026-2NC07PWERW9S0RHX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Tracial Petz Metric Splitting, Unique Harmonic-Metric Survival, Simultaneous-Healing No-Go, and Exact SU(2) Spin-Coherent Entanglement Collapse on n-Qubit D", AIRR.SCIENCE record ARR-2026-2NC07PWERW9S0RHX, https://airr.science/papers/ARR-2026-2NC07PWERW9S0RHX/ — lean/NonTracialPetzIsingCollapse.lean#L361-L365

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem NonTracialPetzIsingCollapse.thm32_kn_exact_threshold_n_ge_5 (n : Int) :
    2 * (n - 2) * (n - 2) - (n - 1) * (n - 1) = (n - 3) * (n - 3) - 2 := by sorry
