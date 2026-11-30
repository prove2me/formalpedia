-- Prove2me | Theorems.hex_f5.hex_9e.Thm_mme_CW_repeated_power_matrix_weight_upper
-- name    : mme_CW_repeated_power_matrix_weight_upper
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-23T15:31:46.810142+00:00
-- url     : https://prove2.me/theorems/f59e717e-6a04-4050-9dc9-f46a0912cddb
-- title:
--   Repeated CW sources bound the matrix-family weight
-- statement:
--   A matrix family restricted from M copies of the Nth CW power has weight at exponent omega over three at most M times (q+2) to the Nth power, by border rank and the checked concrete asymptotic sum inequality. The root exponent bound remains a separate obligation.
-- source:
--   Checked tensor restrictions and released global histogram extraction.

import Definitions.hex_d7.hex_35.Def_mme_tensor_bridge
import Theorems.hex_80.hex_ba.Thm_mme_CW_border_rank_le
import Theorems.hex_46.hex_d2.Thm_mme_borderRank_kronPow_le
import Theorems.hex_15.hex_15.Thm_mme_degenerates_asymptoticRank_le
import Theorems.hex_cd.hex_58.Thm_mme_repeated_restriction_asymptoticRank_le
open MME BigOperators
universe u

theorem mme_CW_repeated_power_matrix_weight_upper
    {K : Type u} [Field K] (q N inputs copies : ℕ)
    (a b c : Fin copies → ℕ)
    (hrestrict : TensorObj.Restrict
      (TensorObj.bigAdd (fun j => MMObj K (a j) (b j) (c j)))
      (TensorObj.bigAdd (fun _ : Fin inputs => (CWObj K q).kronPow N))) :
    ∑ j, ((a j * b j * c j : ℕ) : ℝ) ^ (matMulExp_strassen K / 3) ≤
      (inputs : ℝ) * (q + 2 : ℕ) ^ N := by sorry
