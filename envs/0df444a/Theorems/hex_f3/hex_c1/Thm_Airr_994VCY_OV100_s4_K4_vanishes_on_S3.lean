-- Prove2me | Theorems.hex_f3.hex_c1.Thm_Airr_994VCY_OV100_s4_K4_vanishes_on_S3
-- name    : Airr_994VCY.OV100.s4_K4_vanishes_on_S3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:21:18.98763+00:00
-- url     : https://prove2.me/theorems/f3c14951-be37-5c8a-a10a-2b423a4bdfd1
-- title:
--   S4 K4 vanishes on S3: Self-contained branching certificate: chi_{(2,2)} - chi_{(2,1,1)} + chi_{(1^4)} vanishes
-- statement:
--   Self-contained branching certificate: chi_{(2,2)} - chi_{(2,1,1)} + chi_{(1^4)} vanishes
--       identically on all 6 permutations of S_3 subset S_4 (fixing index 3), certifying
--       d_{(2,2)}(I_4 + itY) = Phi_2(I_4 + itY) - det(I_4 + itY) + t^4 K_4(Y).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_994VCY.OV100.s4_K4_vanishes_on_S3` from `lean/OV100Rank2S4HBSICAdditivityPinch.lean` (`ARR-2026-5PAZ6KP6JP994VCY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rank-2 Relative Hermite--Biehler Dominance in S_4, Qubit SIC-POVM Rigidity, Direct-Sum Fock Additivity, and the Sharp 1/6 Balanced Five-Vector Quadrupole Floor", AIRR.SCIENCE record ARR-2026-5PAZ6KP6JP994VCY, https://airr.science/papers/ARR-2026-5PAZ6KP6JP994VCY/ — lean/OV100Rank2S4HBSICAdditivityPinch.lean#L145-L151

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem Airr_994VCY.OV100.s4_K4_vanishes_on_S3 :
    (perms4.filter (fun p => p.getD 3 0 == 3)).map (fun p => chi22 p - chi211 p + chi1111 p) =
    [0, 0, 0, 0, 0, 0] := by sorry
