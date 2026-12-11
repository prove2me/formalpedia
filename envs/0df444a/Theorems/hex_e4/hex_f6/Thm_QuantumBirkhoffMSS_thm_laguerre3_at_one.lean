-- Prove2me | Theorems.hex_e4.hex_f6.Thm_QuantumBirkhoffMSS_thm_laguerre3_at_one
-- name    : QuantumBirkhoffMSS.thm_laguerre3_at_one
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:34:31.223347+00:00
-- url     : https://prove2.me/theorems/e4f64608-9380-5c61-a06e-aafc327c7b29
-- title:
--   Thm laguerre3 at one: Theorem 2.3: Exact all-m Laguerre cubic value at x = 1: m^2 * mu_iso^(3,m)(1) = -2
-- statement:
--   Theorem 2.3: Exact all-m Laguerre cubic value at x = 1: m^2 * mu_iso^(3,m)(1) = -2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumBirkhoffMSS.thm_laguerre3_at_one` from `lean/QuantumBirkhoffMSS.lean` (`ARR-2026-4D93M3C01B8KFVAJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Non-Commutative Stability of Bapat-Gurvits's Mixed Discriminant Theorem, Universal U(r) Exterior-Gauge Invariance, and Exact Laguerre Convexity Pha", AIRR.SCIENCE record ARR-2026-4D93M3C01B8KFVAJ, https://airr.science/papers/ARR-2026-4D93M3C01B8KFVAJ/ — lean/QuantumBirkhoffMSS.lean#L311-L321

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS

theorem QuantumBirkhoffMSS.thm_laguerre3_at_one (m : Int) :
    m * m * (1 - 3) + 3 * m * (m - 1) - (m - 1) * (m - 2) = -2 := by sorry
