-- Prove2me | solution 1 for MW17.thm_1_1_of_thm_6_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-03T22:39:11.202372+00:00
-- url     : https://prove2.me/submissions/e2ba639a-b057-4025-967e-e38927280845

import Definitions.hex_e1.hex_e8.Def_MW17_defs

/-! Self-contained solution for `MW17.thm_1_1_of_thm_6_1`: helper modules CapB inlined from ~/repos/p2m mw17-p2m/lemmas (commits 56f44f3, 2384ca9). -/

/-!
# CAP-B from CAP-A (`thm_1_1_of_thm_6_1`)

Given the fixed-target obstruction `h61`, a pointwise-universal temperature-one platform would
simulate the packed target `T_N` with `N = 20 (|platform.tileSet| + 1)`; the simulator it
outputs is programmed on the platform (so its inventory is the platform's and its temperature
is one) and its `Simulates` proof contains `EquivalentProductions`, which `h61` forbids.

The headline lives in `MW17.Proofs` for a `type_of%` comparison with the stub
`MW17.thm_1_1_of_thm_6_1` of `Theorems/CapB_of_CapA.lean`.
-/

namespace MW17

namespace Proofs

/-- The flipped-L system `T_N` packed as a target of the universality definition. -/
def packedT.{u} (N : ℕ) : Tile.Simulation.PackedSystem.{u} 2 :=
  ⟨FlippedL.Label.{u} N, inferInstance, FlippedL.system.{u} N⟩

theorem thm_1_1_of_thm_6_1.{u, v}
    (h61 : ∀ {Label : Type v} [DecidableEq Label] (S : Tile.ATAM.System 2 Label),
      S.TemperatureOne → ∀ N : ℕ, 20 * (S.tileSet.card + 1) ≤ N → ∀ (m : ℕ+)
      (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
        (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N)))),
      ¬ Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
        S (FlippedL.system.{u} N))
    {SimulatorLabel : Type v} [DecidableEq SimulatorLabel]
    (platform : Tile.Simulation.TilePlatform 2 SimulatorLabel) :
    ¬ Tile.Simulation.PointwiseUniversalAt platform 1
        (Tile.Blocks.SliceEmbedding.sameDimension 2)
        (Tile.Simulation.FiniteSeedTemperatureOneATAM.{u} (d := 2)) := by
  intro hU
  let N := 20 * (platform.tileSet.card + 1)
  have hclass : Tile.Simulation.FiniteSeedTemperatureOneATAM (packedT.{u} N) :=
    ⟨rfl, (FlippedL.system.{u} N).seed_finite⟩
  obtain ⟨sim⟩ := hU (packedT.{u} N) hclass
  have hcard : 20 * (sim.simulator.tileSet.card + 1) ≤ N := by
    rw [sim.programmed.tileSet_eq]
  exact h61 sim.simulator sim.programmed.temperatureOne N hcard sim.scale sim.representation
    sim.simulates.equivalentProductions

end Proofs

end MW17

open MW17

theorem solution.{u, v}
    (h61 : ∀ {Label : Type v} [DecidableEq Label] (S : Tile.ATAM.System 2 Label),
      S.TemperatureOne → ∀ N : ℕ, 20 * (S.tileSet.card + 1) ≤ N → ∀ (m : ℕ+)
      (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
        (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N)))),
      ¬ Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
        S (FlippedL.system.{u} N))
    {SimulatorLabel : Type v} [DecidableEq SimulatorLabel]
    (platform : Tile.Simulation.TilePlatform 2 SimulatorLabel) :
    ¬ Tile.Simulation.PointwiseUniversalAt platform 1
        (Tile.Blocks.SliceEmbedding.sameDimension 2)
        (Tile.Simulation.FiniteSeedTemperatureOneATAM.{u} (d := 2)) :=
  MW17.Proofs.thm_1_1_of_thm_6_1 h61 platform
