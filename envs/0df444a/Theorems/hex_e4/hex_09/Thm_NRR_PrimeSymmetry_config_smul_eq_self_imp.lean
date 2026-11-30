-- Prove2me | Theorems.hex_e4.hex_09.Thm_NRR_PrimeSymmetry_config_smul_eq_self_imp
-- name    : NRR.PrimeSymmetry.config_smul_eq_self_imp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:11:31.574138+00:00
-- url     : https://prove2.me/theorems/e40994c0-5c98-510b-82a2-61408fa64724
-- title:
--   Prime Symmetry: config smul eq self imp
-- statement:
--   The Prime Symmetry construction uses the config smul eq self imp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/Actions.lean#L73-L77
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/Actions.lean#L73-L77

import Definitions.hex_90.hex_44.Def_NRR_PrimeModel_PrimeSymmetry
import Definitions.hex_3c.hex_e5.Def_NRR_PrimeModel_Actions
set_option autoImplicit true
open NRR
variable {p : ℕ} {hp : Nat.Prime p}
open NRR.PrimeSymmetry

theorem NRR.PrimeSymmetry.config_smul_eq_self_imp
    (g : PrimeSymmetry hp) (s : Config p) (h : g • s = s) :
    g = 1 := by sorry
