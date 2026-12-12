-- Prove2me | Theorems.hex_f9.hex_cc.Thm_Airr_86VV0F_OV97_scaledI_two_step
-- name    : Airr_86VV0F.OV97.scaledI_two_step
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:35:14.485399+00:00
-- url     : https://prove2.me/theorems/f9cc585b-bb5b-5083-8dc7-5aec89035602
-- title:
--   Scaled I two step (ARR-2026-04C7MDBTPZ86VV0F)
-- statement:
--   Formalized theorem `Airr_86VV0F.OV97.scaledI_two_step` from **Boundary Hermite-Biehler Positivity, Even-Index lambda_1 >= 4m Obstructions, Repeated-Eigenvalue and Rank-<=2 Dominance for d_(2,2), and Exact All-n Equicorrelated Hook-to-Permanent Bounds** (`ARR-2026-04C7MDBTPZ86VV0F`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV97HermiteBiehlerPluckerAsymptotics.lean` (`ARR-2026-04C7MDBTPZ86VV0F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Boundary Hermite-Biehler Positivity, Even-Index lambda_1 >= 4m Obstructions, Repeated-Eigenvalue and Rank-<=2 Dominance for d_(2,2), and Exact All-n Equicorrela", AIRR.SCIENCE record ARR-2026-04C7MDBTPZ86VV0F, https://airr.science/papers/ARR-2026-04C7MDBTPZ86VV0F/ — lean/OV97HermiteBiehlerPluckerAsymptotics.lean#L807-L812

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem Airr_86VV0F.OV97.scaledI_two_step (n : Int) (m : Nat) :
    scaledI n (m + 2) =
      n ^ (m + 2) - ((m + 2 : Nat) : Int) * n ^ (m + 1) +
      ((m + 2 : Nat) : Int) * ((m + 1 : Nat) : Int) * scaledI n m := by sorry
