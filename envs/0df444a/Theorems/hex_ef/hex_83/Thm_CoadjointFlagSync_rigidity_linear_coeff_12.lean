-- Prove2me | Theorems.hex_ef.hex_83.Thm_CoadjointFlagSync_rigidity_linear_coeff_12
-- name    : CoadjointFlagSync.rigidity_linear_coeff_12
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:56:27.615775+00:00
-- url     : https://prove2.me/theorems/ef83fac1-0fd2-51db-852c-dd626073709c
-- title:
--   Rigidity linear coeff 12: (13) Exact O(t) rigidity identity for arbitrary skew weights under rot_{12}(t):
-- statement:
--   (13) Exact O(t) rigidity identity for arbitrary skew weights under rot_{12}(t):
--       the linear coefficient in t equals -4 D2 (D1 + D2) (w13 - w23)^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CoadjointFlagSync.rigidity_linear_coeff_12` from `lean/CoadjointFlagSync.lean` (`ARR-2026-1ZKFJKHDMN8A3965`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Universal Coadjoint Orbit, Mixed Quantum State, and Flag-Manifold Synchronization Dichotomy", AIRR.SCIENCE record ARR-2026-1ZKFJKHDMN8A3965, https://airr.science/papers/ARR-2026-1ZKFJKHDMN8A3965/ — lean/CoadjointFlagSync.lean#L280-L286

import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem CoadjointFlagSync.rigidity_linear_coeff_12 (D1 D2 w13 w23 : Int) :
    8 * (w13 * (D1 + D2)) * (w23 * D2)
      - 4 * (w13 * w13 * (D1 + D2) * D2 + w23 * w23 * D2 * (D1 + D2))
      = -4 * D2 * (D1 + D2) * ((w13 - w23) * (w13 - w23)) := by sorry
