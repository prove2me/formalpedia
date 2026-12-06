-- Prove2me | solution 1 for MW17.thm_1_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-03T06:32:39.5307+00:00
-- url     : https://prove2.me/submissions/833b4a94-0ee2-46e3-b5e5-9f61678b7379

import Definitions.hex_e1.hex_e8.Def_MW17_defs
import Theorems.hex_85.hex_d5.Thm_MW17_thm_6_1
import Theorems.hex_04.hex_31.Thm_MW17_thm_1_1_of_thm_6_1

open MW17

theorem solution.{u, v} {SimulatorLabel : Type v} [DecidableEq SimulatorLabel]
    (platform : Tile.Simulation.TilePlatform 2 SimulatorLabel) :
    ¬ Tile.Simulation.PointwiseUniversalAt platform 1
        (Tile.Blocks.SliceEmbedding.sameDimension 2)
        (Tile.Simulation.FiniteSeedTemperatureOneATAM.{u} (d := 2)) := by
  exact thm_1_1_of_thm_6_1.{u, v}
    (fun S ht N hN m R => thm_6_1.{u, v} S ht N hN m R) platform
