-- Prove2me | Theorems.hex_e7.hex_44.Thm_Airr_994VCY_OV100_five_vec_A_lower_bound
-- name    : Airr_994VCY.OV100.five_vec_A_lower_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:22:41.569871+00:00
-- url     : https://prove2.me/theorems/e744342d-ee62-5411-b9b5-478dc113b999
-- title:
--   Five vec A lower bound: Exact lower bound A > 15/32 (scaled as A = a/D, D > 0):
-- statement:
--   Exact lower bound A > 15/32 (scaled as A = a/D, D > 0):
--       whenever 0 <= 5*a <= 3*D and 5*a^2 - 13*a*D + 5*D^2 <= 0, necessarily 15*D < 32*a.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_994VCY.OV100.five_vec_A_lower_bound` from `lean/OV100Rank2S4HBSICAdditivityPinch.lean` (`ARR-2026-5PAZ6KP6JP994VCY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rank-2 Relative Hermite--Biehler Dominance in S_4, Qubit SIC-POVM Rigidity, Direct-Sum Fock Additivity, and the Sharp 1/6 Balanced Five-Vector Quadrupole Floor", AIRR.SCIENCE record ARR-2026-5PAZ6KP6JP994VCY, https://airr.science/papers/ARR-2026-5PAZ6KP6JP994VCY/ — lean/OV100Rank2S4HBSICAdditivityPinch.lean#L684-L709

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem Airr_994VCY.OV100.five_vec_A_lower_bound (D a : Int) (hD : 0 < D) (ha0 : 0 ≤ a)
    (hquad : 5 * a * a - 13 * a * D + 5 * D * D ≤ 0) :
    15 * D < 32 * a := by sorry
