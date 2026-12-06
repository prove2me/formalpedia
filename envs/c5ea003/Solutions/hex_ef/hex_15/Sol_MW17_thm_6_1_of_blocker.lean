-- Prove2me | solution 1 for MW17.thm_6_1_of_blocker
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-03T06:32:37.862326+00:00
-- url     : https://prove2.me/submissions/579cc799-7979-4991-86a9-49b1b5c03b5b

import Definitions.hex_e1.hex_e8.Def_MW17_defs
import Theorems.hex_80.hex_73.Thm_MW17_term1_terminal_extension_low
import Theorems.hex_d3.hex_e7.Thm_MW17_term2_no_low_terminal

open MW17

theorem solution.{u, v} {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (α : S.State) (hα : S.Producible α)
    (hlow : ∀ p ∈ α.1.support, p 1 ≠ hHeight m)
    (hblock : ∀ P : List (PTile Label), HSuccessful S m P → ConflictsWith P α.1) :
    False := by
  obtain ⟨β, hβ, hterm, _, hbelow⟩ :=
    term1_terminal_extension_low.{u, v} S htemp N hN m R hEP α hα hlow hblock
  obtain ⟨p, hp, hge⟩ := term2_no_low_terminal.{u, v} S htemp N hN m R hEP β hβ hterm
  exact absurd (hbelow p hp) (not_lt.mpr hge)
