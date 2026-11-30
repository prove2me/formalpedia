-- Prove2me | Theorems.hex_ee.hex_98.Thm_TunnellMap_LagrangeGaussTests_nontie_pos_down
-- name    : TunnellMap.LagrangeGaussTests.nontie_pos_down
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:55:29.040302+00:00
-- url     : https://prove2.me/theorems/ee9874e8-728b-565b-9414-0f5702a36bda
-- title:
--   Lagrange Gauss Tests: nontie pos down
-- statement:
--   Positive non-tie `2/5 = 0.4`: rounds down to `0`.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L50-L50
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L50-L50

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests

theorem TunnellMap.LagrangeGaussTests.nontie_pos_down : nearestQuot 2 5 = 0 := by sorry
