-- Prove2me | Theorems.hex_f8.hex_65.Thm_Airr_994VCY_OV100_five_vec_Plb_delta_nonneg
-- name    : Airr_994VCY.OV100.five_vec_Plb_delta_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:22:50.689523+00:00
-- url     : https://prove2.me/theorems/f865acda-5bf4-5c0d-9052-a03f01441ca7
-- title:
--   Five vec Plb delta nonneg: Exact quadratic reduction P_lb(A, 2A - delta) >= P_diag(A) (scaled by 90*D^2, A=a/D, delta=d/D):
-- statement:
--   Exact quadratic reduction P_lb(A, 2A - delta) >= P_diag(A) (scaled by 90*D^2, A=a/D, delta=d/D):
--       90*D^2 * P_lb(a/D, (2a-d)/D) = 90*D^2 * P_diag(a/D) + d*(220*a - 67*D - 62*d),
--       which is >= 90*D^2 * P_diag(a/D) whenever 0 <= d <= a and 15*D < 32*a!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_994VCY.OV100.five_vec_Plb_delta_nonneg` from `lean/OV100Rank2S4HBSICAdditivityPinch.lean` (`ARR-2026-5PAZ6KP6JP994VCY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rank-2 Relative Hermite--Biehler Dominance in S_4, Qubit SIC-POVM Rigidity, Direct-Sum Fock Additivity, and the Sharp 1/6 Balanced Five-Vector Quadrupole Floor", AIRR.SCIENCE record ARR-2026-5PAZ6KP6JP994VCY, https://airr.science/papers/ARR-2026-5PAZ6KP6JP994VCY/ — lean/OV100Rank2S4HBSICAdditivityPinch.lean#L711-L745

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem Airr_994VCY.OV100.five_vec_Plb_delta_nonneg (D a d : Int)
    (hd0 : 0 ≤ d) (hda : d ≤ a) (ha_lo : 15 * D < 32 * a) (hD0 : 0 < D) :
    let w := 2 * a - d
    let Plb90 := 42 * a * a + 28 * a * w + 21 * a * D - 62 * w * w + 67 * w * D - 18 * D * D
    let Pdiag90 := -150 * a * a + 155 * a * D - 18 * D * D
    Plb90 = Pdiag90 + d * (220 * a - 67 * D - 62 * d) ∧
    Pdiag90 ≤ Plb90 ∧
    Pdiag90 - 21 * D * D = (3 * D - 5 * a) * (30 * a - 13 * D) := by sorry
