-- Prove2me | Theorems.hex_e6.hex_8d.Thm_Airr_994VCY_OV100_mul_const_r
-- name    : Airr_994VCY.OV100.mul_const_r
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:20:51.468764+00:00
-- url     : https://prove2.me/theorems/e68d7af4-c865-511f-84e5-3a55caa5580c
-- title:
--   Mul const r: Helper to bubble an integer constant k to the front of a product in simp
-- statement:
--   Helper to bubble an integer constant k to the front of a product in simp.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_994VCY.OV100.mul_const_r` from `lean/OV100Rank2S4HBSICAdditivityPinch.lean` (`ARR-2026-5PAZ6KP6JP994VCY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rank-2 Relative Hermite--Biehler Dominance in S_4, Qubit SIC-POVM Rigidity, Direct-Sum Fock Additivity, and the Sharp 1/6 Balanced Five-Vector Quadrupole Floor", AIRR.SCIENCE record ARR-2026-5PAZ6KP6JP994VCY, https://airr.science/papers/ARR-2026-5PAZ6KP6JP994VCY/ — lean/OV100Rank2S4HBSICAdditivityPinch.lean#L38-L39

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem Airr_994VCY.OV100.mul_const_r (x k : Int) : x * k = k * x := by sorry
