-- Prove2me | Theorems.hex_e3.hex_db.Thm_SensitivityCampaign_reach_2144
-- name    : SensitivityCampaign.reach_2144
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-11-29T10:06:01.240254+00:00
-- url     : https://prove2.me/theorems/e3db3e4a-1838-527d-8592-b19f5a8e9990
-- title:
--   Block sensitivity versus sensitivity, exponent $2.144$
-- statement:
--   For every real $\varepsilon>0$ and integer $S\ge 2$, there is a total Boolean function $f$ with $s(f)\ge S$ and $\operatorname{bs}(f)\ge s(f)^{2.144-\varepsilon}$.
-- source:
--   Five-stage rank-profile construction from the block sensitivity versus sensitivity campaign, with signed cyclic tournaments and a unary Paley tournament.

import Definitions.hex_03.hex_e4.Def_SensitivityCampaign

theorem SensitivityCampaign.reach_2144 :
    SensitivityCampaign.AchievesExponent (2.144 : ℝ) := by sorry
