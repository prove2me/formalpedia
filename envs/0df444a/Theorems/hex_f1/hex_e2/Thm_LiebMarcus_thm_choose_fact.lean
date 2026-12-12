-- Prove2me | Theorems.hex_f1.hex_e2.Thm_LiebMarcus_thm_choose_fact
-- name    : LiebMarcus.thm_choose_fact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:38:46.32387+00:00
-- url     : https://prove2.me/theorems/f1e26988-70d6-5b0d-96ed-536e282efe80
-- title:
--   Thm choose fact: Exact factorial identity used in Theorem 1 Cauchy-Schwarz splitting:
-- statement:
--   Exact factorial identity used in Theorem 1 Cauchy-Schwarz splitting:
--       choose q k * fact k * fact (q - k) = fact q.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LiebMarcus.thm_choose_fact` from `lean/LiebMarcusStability.lean` (`ARR-2026-2QFNHA1BMR8MTBCX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "An Exact Real-versus-Complex Exponential Phase Transition in Lieb's Permanent Inequality and Quantitative Marcus Stability on the Elliptope", AIRR.SCIENCE record ARR-2026-2QFNHA1BMR8MTBCX, https://airr.science/papers/ARR-2026-2QFNHA1BMR8MTBCX/ — lean/LiebMarcusStability.lean#L225-L266

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem LiebMarcus.thm_choose_fact (q k : Nat) (hk : k ≤ q) :
    choose q k * fact k * fact (q - k) = fact q := by sorry
