-- Prove2me | Theorems.hex_e8.hex_a8.Thm_Airr_86VV0F_OV97_equicorr_perm_upper_all_n
-- name    : Airr_86VV0F.OV97.equicorr_perm_upper_all_n
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:37:13.051093+00:00
-- url     : https://prove2.me/theorems/e8a8eb6a-ead3-59fb-9db7-538479191e52
-- title:
--   Equicorr perm upper all n: UNCONDITIONAL ALL-n >= 3 UPPER BOUND (Theorem 4.2(b)):
-- statement:
--   UNCONDITIONAL ALL-n >= 3 UPPER BOUND (Theorem 4.2(b)):
--       per(Y_n) / bar_Phi_2(Y_n) <= n/2 - 1/8 for EVERY n >= 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_86VV0F.OV97.equicorr_perm_upper_all_n` from `lean/OV97HermiteBiehlerPluckerAsymptotics.lean` (`ARR-2026-04C7MDBTPZ86VV0F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Boundary Hermite-Biehler Positivity, Even-Index lambda_1 >= 4m Obstructions, Repeated-Eigenvalue and Rank-<=2 Dominance for d_(2,2), and Exact All-n Equicorrela", AIRR.SCIENCE record ARR-2026-04C7MDBTPZ86VV0F, https://airr.science/papers/ARR-2026-04C7MDBTPZ86VV0F/ — lean/OV97HermiteBiehlerPluckerAsymptotics.lean#L1321-L1354

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem Airr_86VV0F.OV97.equicorr_perm_upper_all_n (n : Nat) (hn : 3 ≤ n) :
    8 * ((n : Int) - 1) * scaledI (n : Int) (n - 2) ≤ (4 * (n : Int) - 1) * (n : Int) ^ (n - 2) := by sorry
