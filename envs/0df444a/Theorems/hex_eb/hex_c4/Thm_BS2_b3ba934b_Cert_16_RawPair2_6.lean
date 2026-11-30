-- Prove2me | Theorems.hex_eb.hex_c4.Thm_BS2_b3ba934b_Cert_16_RawPair2_6
-- name    : BS2_b3ba934b_Cert_16_RawPair2_6
-- status  : Proved
-- author  : @yousofy
-- created : 2026-10-27T20:29:46.883609+00:00
-- url     : https://prove2.me/theorems/ebc42ff4-9c66-48ce-9e88-ed63d8dac5ba
-- title:
--   Sensitivity separation: Endpoint16RawPair2_6 raw_pair_bound checkpoint
-- statement:
--   The exact finite numeric assertion from Endpoint16RawPair2_6. The interface exposes the statement independently of the original certificate proof source; its complete proof must be verified before any dependent goal is submitted.
-- source:
--   Attached verified checkpoint block_sensitivity_three_bounds; lean_project/Endpoint16RawPair2_6.lean; original SHA-256 64e1cad772e0d35293ccced0093e4186c9807a22826cfc3170a9b24ab8676a62; campaign https://prove2.me/campaigns/block-sensitivity-vs-sensitivity

import Definitions.hex_6c.hex_2b.Def_BS2_b3ba934b_Endpoint16NumericData
import Definitions.hex_fa.hex_03.Def_BS2_b3ba934b_Endpoint16RawData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
open ThreeBoundNumeric ThreeBoundFullProfile
open ThreeBoundMinmaxNumeric ThreeBoundMinmaxNumeric.Endpoint16

theorem BS2_b3ba934b_Cert_16_RawPair2_6 : (ThreeBoundMinmaxA.rawAExpr 16 caps records
    (recipe 2 3) (recipe 2 3)).eval profile2≤7370794181513951641388310720000000000000000000000000000000000000000000000 := by sorry
