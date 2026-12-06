-- Prove2me | solution 1 for MW17.thm_6_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-03T06:32:38.867391+00:00
-- url     : https://prove2.me/submissions/fd7005af-9086-4f2b-8911-dbd0230de388

import Definitions.hex_e1.hex_e8.Def_MW17_defs
import Theorems.hex_5e.hex_57.Thm_MW17_section6_blocker
import Theorems.hex_ef.hex_15.Thm_MW17_thm_6_1_of_blocker

open MW17

theorem solution.{u, v} {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N)))) :
    ¬ Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N) := by
  intro hEP
  obtain ⟨α, hα, hlow, hblock⟩ := section6_blocker.{u, v} S htemp N hN m R hEP
  exact thm_6_1_of_blocker.{u, v} S htemp N hN m R hEP α hα hlow hblock
