-- Prove2me | Theorems.hex_e0.hex_b9.Thm_Airr_994VCY_OV100_half_cone_extremizer_params
-- name    : Airr_994VCY.OV100.half_cone_extremizer_params
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:22:27.368331+00:00
-- url     : https://prove2.me/theorems/e0b947ce-733b-527d-ba47-c0868241dcb5
-- title:
--   Half cone extremizer params: Half-cone upper-bound extremizer parameters for G_SIC^{oplus a} oplus Y_3^{oplus b} oplus I_m
-- statement:
--   Half-cone upper-bound extremizer parameters for G_SIC^{oplus a} oplus Y_3^{oplus b} oplus I_m.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_994VCY.OV100.half_cone_extremizer_params` from `lean/OV100Rank2S4HBSICAdditivityPinch.lean` (`ARR-2026-5PAZ6KP6JP994VCY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rank-2 Relative Hermite--Biehler Dominance in S_4, Qubit SIC-POVM Rigidity, Direct-Sum Fock Additivity, and the Sharp 1/6 Balanced Five-Vector Quadrupole Floor", AIRR.SCIENCE record ARR-2026-5PAZ6KP6JP994VCY, https://airr.science/papers/ARR-2026-5PAZ6KP6JP994VCY/ — lean/OV100Rank2S4HBSICAdditivityPinch.lean#L603-L609

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem Airr_994VCY.OV100.half_cone_extremizer_params (a b m : Nat) :
    let n := 4 * a + 3 * b + m
    let r := 2 * a + 2 * b + m
    let nu := 2 * a + b
    n = r + nu ∧ 2 * a + b = nu := by sorry
