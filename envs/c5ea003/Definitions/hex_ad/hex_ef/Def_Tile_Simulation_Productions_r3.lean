-- Prove2me | Definitions.hex_ad.hex_ef.Def_Tile_Simulation_Productions_r3
-- name    : Tile_Simulation_Productions_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-15T18:32:28.109116+00:00
-- url     : https://prove2.me/theorems/adef7894-e0e6-4150-8afc-469d8c243b75
-- title:
--   Tile.Simulation.Productions
-- statement:
--   Module `Tile.Simulation.Productions` of the tile formalization, verbatim at repository commit `93b58c9d`, with project imports pointing at the sibling definition bundles and diagnostic commands removed. Republished under a new name because platform definitions are immutable and this module's text, or the text of something it imports, changed with the seed-interface repair (ERRATA F5: the seedBond field is deleted; the seed is indexed by its own boundary pattern).
-- source:
--   https://github.com/xiangyazi24/tile/blob/93b58c9d3cf643f7be65e6ca45b598d258fd5ec5/Tile/Simulation/Productions.lean

import Definitions.hex_31.hex_2f.Def_Tile_ATAM_Terminal_r3
import Definitions.hex_b9.hex_17.Def_Tile_Blocks_Clean_r3

/-!
# Raw production images and equivalent productions

The repaired block map returns a raw target configuration.  These predicates
state legality, producibility, and terminality by exhibiting target system
states with that raw value.  Consequently Definition 2.1's image equalities
prove assemblyhood instead of presupposing it in the decoder codomain.
-/

namespace Tile
namespace ATAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Production between raw configurations, witnessed by legal system states. -/
def RawProduces (S : System d Label)
    (before after : RawAssembly d (GluePort Label)) : Prop :=
  ∃ beforeState afterState : S.State,
    beforeState.1 = before ∧ afterState.1 = after ∧
      S.Produces beforeState afterState

/-- A raw configuration is the value of a producible legal state. -/
def RawProducible (S : System d Label)
    (assembly : RawAssembly d (GluePort Label)) : Prop :=
  ∃ state : S.State, S.Producible state ∧ state.1 = assembly

/-- A raw configuration is the value of a producible terminal legal state. -/
def RawTerminal (S : System d Label)
    (assembly : RawAssembly d (GluePort Label)) : Prop :=
  ∃ state : S.State,
    S.Producible state ∧ S.Terminal state ∧ state.1 = assembly

/-- The source set `A[S]`, presented as raw configurations. -/
def producibleAssemblies (S : System d Label) :
    Set (RawAssembly d (GluePort Label)) :=
  {assembly | S.RawProducible assembly}

/-- The source set of producible terminal assemblies. -/
def terminalAssemblies (S : System d Label) :
    Set (RawAssembly d (GluePort Label)) :=
  {assembly | S.RawTerminal assembly}

theorem rawProduces_of_produces (S : System d Label)
    {before after : S.State} (h : S.Produces before after) :
    S.RawProduces before.1 after.1 :=
  ⟨before, after, rfl, rfl, h⟩

theorem rawProducible_of_producible (S : System d Label)
    {assembly : S.State} (h : S.Producible assembly) :
    S.RawProducible assembly.1 :=
  ⟨assembly, h, rfl⟩

theorem rawTerminal_of_terminal (S : System d Label)
    {assembly : S.State} (hprod : S.Producible assembly)
    (hterminal : S.Terminal assembly) :
    S.RawTerminal assembly.1 :=
  ⟨assembly, hprod, hterminal, rfl⟩

theorem seed_rawProducible (S : System d Label) :
    S.RawProducible S.seed :=
  ⟨S.seedState, S.seed_producible, rfl⟩

/-- Raw production is reflexive on every legal state value. -/
theorem rawProduces_refl (S : System d Label) (assembly : S.State) :
    S.RawProduces assembly.1 assembly.1 :=
  S.rawProduces_of_produces
    (FiniteProduces.toProduces S (S.dynamics.produces_refl assembly))

end System
end ATAM

namespace Simulation

open ATAM

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]

/-- Raw target configurations obtained from simulator-producible states. -/
def representedProducible
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel) :
    Set (RawAssembly targetDim (GluePort TargetLabel)) :=
  {target | ∃ source : simulator.State,
    simulator.Producible source ∧
      R.represented slice source.1 = target}

/-- Raw target configurations obtained from terminal simulator-producible
states. -/
def representedTerminal
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel) :
    Set (RawAssembly targetDim (GluePort TargetLabel)) :=
  {target | ∃ source : simulator.State,
    simulator.Producible source ∧ simulator.Terminal source ∧
      R.represented slice source.1 = target}

/-- The exact production/clean fragment used by the negative lower bound.
It deliberately omits terminal-image equality and step/fiber simulation:
those stronger clauses play no role in selecting the critical source run. -/
structure ProductionCore
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) : Prop where
  sound : ∀ source : simulator.State, simulator.Producible source →
    target.RawProducible (R.represented slice source.1)
  complete : ∀ targetState : target.State, target.Producible targetState →
    ∃ source : simulator.State,
      simulator.Producible source ∧
        R.represented slice source.1 = targetState.1
  clean : ∀ source : simulator.State, simulator.Producible source →
    R.MapsCleanly slice source.1

/-- Source Definition 2.1 under the typed page-11 repair. -/
structure EquivalentProductions
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) : Prop where
  producible_images :
    representedProducible R slice simulator = target.producibleAssemblies
  terminal_images :
    representedTerminal R slice simulator = target.terminalAssemblies
  clean : ∀ source : simulator.State, simulator.Producible source →
    R.MapsCleanly slice source.1

namespace EquivalentProductions

variable
    {R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel))}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {simulator : System simulatorDim SimulatorLabel}
    {target : System targetDim TargetLabel}

/-- Producible-image equality supplies target legality and producibility for
every decoded simulator-producible state. -/
theorem image_sound (h : EquivalentProductions R slice simulator target)
    {source : simulator.State} (hsource : simulator.Producible source) :
    target.RawProducible (R.represented slice source.1) := by
  have hmem : R.represented slice source.1 ∈
      representedProducible R slice simulator :=
    ⟨source, hsource, rfl⟩
  rw [h.producible_images] at hmem
  exact hmem

/-- Every target-producible state has a simulator-producible preimage. -/
theorem image_complete (h : EquivalentProductions R slice simulator target)
    {targetState : target.State} (htarget : target.Producible targetState) :
    ∃ source : simulator.State,
      simulator.Producible source ∧
        R.represented slice source.1 = targetState.1 := by
  have hmem : targetState.1 ∈ target.producibleAssemblies :=
    ⟨targetState, htarget, rfl⟩
  rw [← h.producible_images] at hmem
  exact hmem

/-- Full equivalent productions supplies the smaller production-only core. -/
theorem productionCore (h : EquivalentProductions R slice simulator target) :
    ProductionCore R slice simulator target where
  sound := fun _ hsource => h.image_sound hsource
  complete := fun _ htarget => h.image_complete htarget
  clean := h.clean

/-- Terminal-image equality maps every terminal simulator result to a
terminal target result. -/
theorem terminal_sound (h : EquivalentProductions R slice simulator target)
    {source : simulator.State} (hsource : simulator.Producible source)
    (hterminal : simulator.Terminal source) :
    target.RawTerminal (R.represented slice source.1) := by
  have hmem : R.represented slice source.1 ∈
      representedTerminal R slice simulator :=
    ⟨source, hsource, hterminal, rfl⟩
  rw [h.terminal_images] at hmem
  exact hmem

/-- Every target-producible terminal state has a terminal
simulator-producible preimage. -/
theorem terminal_complete
    (h : EquivalentProductions R slice simulator target)
    {targetState : target.State} (htarget : target.Producible targetState)
    (hterminal : target.Terminal targetState) :
    ∃ source : simulator.State,
      simulator.Producible source ∧ simulator.Terminal source ∧
        R.represented slice source.1 = targetState.1 := by
  have hmem : targetState.1 ∈ target.terminalAssemblies :=
    ⟨targetState, htarget, hterminal, rfl⟩
  rw [← h.terminal_images] at hmem
  exact hmem

end EquivalentProductions
end Simulation
end Tile


