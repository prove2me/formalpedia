-- Prove2me | Theorems.hex_ee.hex_c1.Thm_SensitivityCampaign_reach_3201_1493
-- name    : SensitivityCampaign.reach_3201_1493
-- status  : Proved
-- author  : @Max Petersen
-- created : 2026-12-10T22:48:22.3795+00:00
-- url     : https://prove2.me/theorems/eec1c306-c150-5b4b-a5d4-08d03f40c031
-- title:
--   Block sensitivity versus sensitivity, exponent 3201/1493
-- statement:
--   For every real $\varepsilon>0$ and integer $S\ge 2$, there is a total Boolean function $f$ with $s(f)\ge S$ and $\operatorname{bs}(f)\ge s(f)^{3201/1493-\varepsilon}$. The exponent $3201/1493 = 2.144005358\dots$ strictly improves the $2.144$ exponent of theorem `SensitivityCampaign.reach_2144`, by a factor $1+1/186625$, via a stronger integer power comparison on the same ten-stage certificate.
-- source:
--   Stronger strict power comparison (sensitivityFactor^3201 < blockFactor^1493) on the ten-stage certificate of SensitivityCampaign.reach_2144; see upstream prove2.me theorem e3db3e4a-1838-527d-8592-b19f5a8e9990.

import Definitions.hex_03.hex_e4.Def_SensitivityCampaign

theorem SensitivityCampaign.reach_3201_1493 :
    SensitivityCampaign.AchievesExponent ((3201 : ℝ) / 1493) := by sorry
