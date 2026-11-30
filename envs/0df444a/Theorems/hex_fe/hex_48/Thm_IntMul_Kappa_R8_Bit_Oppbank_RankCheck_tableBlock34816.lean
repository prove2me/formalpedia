-- Prove2me | Theorems.hex_fe.hex_48.Thm_IntMul_Kappa_R8_Bit_Oppbank_RankCheck_tableBlock34816
-- name    : IntMul.Kappa.R8.Bit.Oppbank.RankCheck.tableBlock34816
-- status  : Proved
-- author  : @immiq
-- created : 2026-11-25T06:45:33.694819+00:00
-- url     : https://prove2.me/theorems/fe487ef0-05b7-4974-83be-7eabac93818c
-- title:
--   R8 opp-bank dimension table, indices 34816–36863
-- statement:
--   For every node index $n$ in the half-open interval $[34816,36864)$, the sparse rank checker accepts the published dimension entry. The interval is one part of the rank-table check for the densified ND projectors.
-- source:
--   Rank-table verification for IntMul.Kappa.R8.Bit.Oppbank.Pc_rank_ND, https://prove2.me/theorems/590a9ee0-cecb-41be-b425-cdf41014939d

import Definitions.hex_90.hex_43.Def_IntMul_Kappa_R8_OppbankRankCheck
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 4000

open IntMul.Kappa.R8.Bit.Oppbank.RankCheck

theorem IntMul.Kappa.R8.Bit.Oppbank.RankCheck.tableBlock34816 : ∀ n : ℕ, 34816 ≤ n → n < 36864 → nodeCheck n = true := by sorry
