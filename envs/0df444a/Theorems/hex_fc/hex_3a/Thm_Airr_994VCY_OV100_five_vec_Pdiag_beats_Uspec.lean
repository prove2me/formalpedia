-- Prove2me | Theorems.hex_fc.hex_3a.Thm_Airr_994VCY_OV100_five_vec_Pdiag_beats_Uspec
-- name    : Airr_994VCY.OV100.five_vec_Pdiag_beats_Uspec
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:24:14.914401+00:00
-- url     : https://prove2.me/theorems/fc3a1356-5f78-5e5c-8113-ad416b084ba0
-- title:
--   Five vec Pdiag beats Uspec: Exact Subcase 3b right-endpoint dominance P_diag(2*(4/5 - 1/l1)) >= U_spec(l1) for l1 in [11/6, 2]:
-- statement:
--   Exact Subcase 3b right-endpoint dominance P_diag(2*(4/5 - 1/l1)) >= U_spec(l1) for l1 in [11/6, 2]:
--       Writing l1 = L/D and u = 2*D - L (0 <= 6*u <= D), the exact difference numerator is
--       5 * u * (12*D^3 + 11*u*D^2 - 248*u^2*D - 4*u^3) >= 0, strictly > 0 whenever L < 2*D!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_994VCY.OV100.five_vec_Pdiag_beats_Uspec` from `lean/OV100Rank2S4HBSICAdditivityPinch.lean` (`ARR-2026-5PAZ6KP6JP994VCY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rank-2 Relative Hermite--Biehler Dominance in S_4, Qubit SIC-POVM Rigidity, Direct-Sum Fock Additivity, and the Sharp 1/6 Balanced Five-Vector Quadrupole Floor", AIRR.SCIENCE record ARR-2026-5PAZ6KP6JP994VCY, https://airr.science/papers/ARR-2026-5PAZ6KP6JP994VCY/ — lean/OV100Rank2S4HBSICAdditivityPinch.lean#L882-L960

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem Airr_994VCY.OV100.five_vec_Pdiag_beats_Uspec (D L : Int) (hD : 0 < D) (hlo : 11 * D ≤ 6 * L) (hhi : L ≤ 2 * D) :
    let u := 2 * D - L
    let Qden := (2 * L - 5 * D) * (2 * L - 5 * D) + 8 * (D * D)
    let P_num := -12 * ((4 * L - 5 * D) * (4 * L - 5 * D)) + 31 * L * (4 * L - 5 * D) - 9 * (L * L)
    let U_num := 5 * D * Qden + 20 * L * (5 * D - L) * D - 8 * L * Qden
    P_num * Qden - 9 * L * U_num =
      5 * u * (12 * D * D * D + 11 * u * D * D - 248 * u * u * D - 4 * u * u * u) ∧
    0 < 12 * D * D * D + 11 * u * D * D - 248 * u * u * D - 4 * u * u * u ∧
    9 * L * U_num ≤ P_num * Qden := by sorry
