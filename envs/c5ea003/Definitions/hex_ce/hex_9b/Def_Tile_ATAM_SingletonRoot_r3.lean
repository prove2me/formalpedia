-- Prove2me | Definitions.hex_ce.hex_9b.Def_Tile_ATAM_SingletonRoot_r3
-- name    : Tile_ATAM_SingletonRoot_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-15T17:11:50.212375+00:00
-- url     : https://prove2.me/theorems/ce9be42c-4592-4486-bce0-44a193bf4ac7
-- title:
--   Tile.ATAM.SingletonRoot
-- statement:
--   Module `Tile.ATAM.SingletonRoot` of the tile formalization, verbatim at repository commit `93b58c9d`, with project imports pointing at the sibling definition bundles and diagnostic commands removed. Republished under a new name because platform definitions are immutable and this module's text, or the text of something it imports, changed with the seed-interface repair (ERRATA F5: the seedBond field is deleted; the seed is indexed by its own boundary pattern).
-- source:
--   https://github.com/xiangyazi24/tile/blob/93b58c9d3cf643f7be65e6ca45b598d258fd5ec5/Tile/ATAM/SingletonRoot.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Definitions.hex_7c.hex_fa.Def_Tile_ATAM_Connectivity_r3
import Definitions.hex_e4.hex_ed.Def_Tile_ATAM_Replay_r3
import Definitions.hex_c6.hex_d8.Def_Tile_ATAM_Reseed_r3

/-!
# Replacing a finite temperature-one seed by one root tile

A stable temperature-one seed is connected by positive bonds.  Starting from
any occupied seed cell, those bonds therefore give legal one-tile attachment
routes to every other seed cell.  Finiteness of the seed support lets us replay
finitely many such routes and reconstruct the entire original seed.

This module turns that argument into a reusable construction.  The resulting
system has a singleton distinguished seed and exactly the original glue law,
tile inventory, and temperature.  Its state space and dynamics are related to
the original system by the identity-on-assemblies reseeding equivalence.
-/

namespace Tile
namespace ATAM
namespace System
namespace SingletonRoot

variable {d : ℕ} {Label : Type*}

/-! ## 1. The singleton legal state -/

/-- The raw singleton containing `tile` at `root`. -/
def raw (root : Geometry.Position d) (tile : TileType d (GluePort Label)) :
    RawAssembly d (GluePort Label) :=
  Configuration.empty.place root tile

/-- The support of the raw root assembly is exactly its root cell. -/
@[simp]
theorem raw_support (root : Geometry.Position d)
    (tile : TileType d (GluePort Label)) :
    (raw root tile).support = {root} := by
  rw [raw, Configuration.support_place]
  simp [Configuration.support, Configuration.empty]

/-- A raw root assembly contains its advertised tile at the root. -/
@[simp]
theorem raw_root (root : Geometry.Position d)
    (tile : TileType d (GluePort Label)) :
    raw root tile root = some tile := by
  simp [raw, Configuration.place]

/-- A raw root assembly is empty away from its root. -/
theorem raw_of_ne {root p : Geometry.Position d}
    (tile : TileType d (GluePort Label)) (hne : p ≠ root) :
    raw root tile p = none := by
  simp [raw, Configuration.place, hne]

/-- A singleton raw configuration is a nonempty connected assembly. -/
theorem raw_isAssembly (root : Geometry.Position d)
    (tile : TileType d (GluePort Label)) :
    IsAssembly (raw root tile) := by
  rw [IsAssembly, raw_support]
  constructor
  · exact Set.singleton_nonempty root
  · intro p hp q hq
    simp only [Set.mem_singleton_iff] at hp hq
    subst p
    subst q
    exact Relation.ReflTransGen.refl

/-- A singleton is binding-connected for every interaction law. -/
theorem raw_bindingConnected (law : Model.InteractionLaw (GluePort Label))
    (root : Geometry.Position d) (tile : TileType d (GluePort Label)) :
    BindingConnected law (raw root tile) := by
  rw [BindingConnected, raw_support]
  intro p hp q hq
  simp only [Set.mem_singleton_iff] at hp hq
  subst p
  subst q
  exact Relation.ReflTransGen.refl

variable [DecidableEq Label]

/-- The singleton root is a subconfiguration of the original seed whenever
the advertised root tile occurs there. -/
theorem raw_le_seed (T : System d Label) {root : Geometry.Position d}
    {tile : TileType d (GluePort Label)} (hroot : T.seed root = some tile) :
    Configuration.IsSubconfiguration (raw root tile) T.seed := by
  intro p candidate hcandidate
  by_cases hpr : p = root
  · subst p
    have htile : tile = candidate :=
      Configuration.value_unique (raw_root root tile) hcandidate
    simpa [htile] using hroot
  · rw [raw_of_ne tile hpr] at hcandidate
    contradiction

/-- Package an occupied seed tile as a legal singleton state of the original
temperature-one system. -/
def state (T : System d Label) (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (hroot : T.seed root = some tile) : T.State := by
  refine ⟨raw root tile, ?_⟩
  refine ⟨?_, raw_isAssembly root tile, ?_⟩
  · intro p candidate hcandidate
    exact T.seed_usesOnly p candidate (raw_le_seed T hroot p candidate hcandidate)
  · have hstableOne :
        Stable 1 T.glue.interactionLaw (raw root tile) :=
      stable_one_of_bindingConnected
        (raw_bindingConnected T.glue.interactionLaw root tile)
    unfold TemperatureOne at htemperature
    simpa only [htemperature] using hstableOne

/-- The packaged singleton state's raw assembly is the singleton construction. -/
@[simp]
theorem state_val (T : System d Label) (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (hroot : T.seed root = some tile) :
    (state T htemperature hroot).1 = raw root tile := rfl

/-- The singleton legal state has finite support. -/
theorem state_finite (T : System d Label) (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (hroot : T.seed root = some tile) :
    (state T htemperature hroot).1.support.Finite := by
  rw [state_val, raw_support]
  exact Set.finite_singleton root

/-! ## 2. Positive-bond reconstruction of the original seed -/

omit [DecidableEq Label] in
private theorem exists_value_of_mem_support
    {assembly : RawAssembly d (GluePort Label)} {p : Geometry.Position d}
    (hp : p ∈ assembly.support) :
    ∃ tile, assembly p = some tile := by
  cases hvalue : assembly p with
  | none => exact (hp hvalue).elim
  | some tile => exact ⟨tile, rfl⟩

private theorem grow_along_binding_path
    (T : System d Label) (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hrootSeed : T.seed root = some rootTile)
    {current : T.State}
    (hrootCurrent : current.1 root = some rootTile)
    (hcurrentSeed : Configuration.IsSubconfiguration current.1 T.seed)
    {p : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (hpSeed : T.seed p = some tile)
    (hpath : Relation.ReflTransGen
      (Geometry.RestrictedEdge (Bonded T.glue.interactionLaw T.seed)
        T.seed.support) root p) :
    ∃ finish : T.State,
      T.FiniteProduces current finish ∧
        Configuration.IsSubconfiguration finish.1 T.seed ∧
          finish.1 p = some tile := by
  induction hpath generalizing current tile with
  | refl =>
      have htile : rootTile = tile :=
        Configuration.value_unique hrootSeed hpSeed
      subst tile
      exact ⟨current, Relation.ReflTransGen.refl, hcurrentSeed, hrootCurrent⟩
  | @tail middle endpoint hprefix hedge ih =>
      rcases exists_value_of_mem_support hedge.1 with
        ⟨middleTile, hmiddleSeed⟩
      rcases ih hrootCurrent hcurrentSeed hmiddleSeed with
        ⟨reached, hcurrentReached, hreachedSeed, hmiddleReached⟩
      cases hendpointReached : reached.1 endpoint with
      | none =>
          have hroute : PositiveRouteStep T.glue.interactionLaw
              (middle, middleTile) (endpoint, tile) :=
            PositiveRouteStep.of_bonded hmiddleSeed hpSeed hedge.2.2
          have hattach : T.CanAttach reached endpoint tile :=
            CanAttach.of_positiveRouteStep T htemperature reached
              (parent := (middle, middleTile)) (child := (endpoint, tile))
              hmiddleReached (T.seed_usesOnly endpoint tile hpSeed)
              hendpointReached hroute
          let finish := T.attachState reached endpoint tile hattach
          have hreachedFinish : T.OneStep reached finish :=
            T.canAttach_oneStep reached endpoint tile hattach
          have hfinishSeed :
              Configuration.IsSubconfiguration finish.1 T.seed := by
            rw [T.attachState_val]
            exact Configuration.place_le_of_le_of_value
              hreachedSeed endpoint tile hpSeed
          have hfinishEndpoint : finish.1 endpoint = some tile := by
            rw [T.attachState_val]
            exact Configuration.place_same reached.1 endpoint tile
          exact ⟨finish, hcurrentReached.tail hreachedFinish,
            hfinishSeed, hfinishEndpoint⟩
      | some existing =>
          have hseedExisting : T.seed endpoint = some existing :=
            hreachedSeed endpoint existing hendpointReached
          have hexisting : existing = tile :=
            Configuration.value_unique hseedExisting hpSeed
          subst existing
          exact ⟨reached, hcurrentReached, hreachedSeed, hendpointReached⟩

private theorem grow_finite_seed_subset
    (T : System d Label) (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hrootSeed : T.seed root = some rootTile)
    (hconnected : BindingConnected T.glue.interactionLaw T.seed)
    (points : Finset (Geometry.Position d))
    (hpoints : ∀ p ∈ points, p ∈ T.seed.support)
    {current : T.State}
    (hrootCurrent : current.1 root = some rootTile)
    (hcurrentSeed : Configuration.IsSubconfiguration current.1 T.seed) :
    ∃ finish : T.State,
      T.FiniteProduces current finish ∧
        Configuration.IsSubconfiguration finish.1 T.seed ∧
          ∀ p ∈ points, finish.1 p = T.seed p := by
  induction points using Finset.induction_on generalizing current with
  | empty =>
      exact ⟨current, Relation.ReflTransGen.refl, hcurrentSeed, by simp⟩
  | @insert p points hp ih =>
      have hpSupport : p ∈ T.seed.support := hpoints p (Finset.mem_insert_self _ _)
      have hrestSupport : ∀ q ∈ points, q ∈ T.seed.support := by
        intro q hq
        exact hpoints q (Finset.mem_insert_of_mem hq)
      rcases ih hrestSupport hrootCurrent hcurrentSeed with
        ⟨middle, hcurrentMiddle, hmiddleSeed, hmiddleCovers⟩
      have hrootMiddle : middle.1 root = some rootTile :=
        hcurrentMiddle.isSubconfiguration T root rootTile hrootCurrent
      rcases exists_value_of_mem_support hpSupport with ⟨tile, hpSeed⟩
      have hrootSupport : root ∈ T.seed.support := by
        simp [Configuration.support, hrootSeed]
      have hpath := hconnected hrootSupport hpSupport
      rcases grow_along_binding_path T htemperature hrootSeed hrootMiddle
          hmiddleSeed hpSeed hpath with
        ⟨finish, hmiddleFinish, hfinishSeed, hfinishP⟩
      have hmiddleLeFinish := hmiddleFinish.isSubconfiguration T
      refine ⟨finish, hcurrentMiddle.trans hmiddleFinish, hfinishSeed, ?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hfinishP.trans hpSeed.symm
      · have hmiddleQ := hmiddleCovers q hq
        cases hmiddleValue : middle.1 q with
        | none =>
            have hseedNone : T.seed q = none := hmiddleQ.symm.trans hmiddleValue
            exact (hrestSupport q hq hseedNone).elim
        | some existing =>
            calc
              finish.1 q = some existing :=
                hmiddleLeFinish q existing hmiddleValue
              _ = middle.1 q := hmiddleValue.symm
              _ = T.seed q := hmiddleQ

/-- Any occupied seed tile of a finite stable temperature-one system can serve
as a singleton start from which the complete original seed is finitely grown.
No producibility premise is assumed: the history is derived from stability,
positive bonds, and finite support. -/
theorem finiteProduces_seed (T : System d Label)
    (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hroot : T.seed root = some rootTile) :
    T.FiniteProduces (state T htemperature hroot) T.seedState := by
  have hstableOne : Stable 1 T.glue.interactionLaw T.seed := by
    unfold TemperatureOne at htemperature
    simpa only [htemperature] using T.seed_stable
  have hconnected : BindingConnected T.glue.interactionLaw T.seed :=
    bindingConnected_of_stable_one hstableOne
  let points : Finset (Geometry.Position d) := T.seed_finite.toFinset
  have hpoints : ∀ p ∈ points, p ∈ T.seed.support := by
    intro p hp
    simpa [points] using hp
  have hrootState :
      (state T htemperature hroot).1 root = some rootTile := by
    rw [state_val, raw_root]
  have hrootLeSeed : Configuration.IsSubconfiguration
      (state T htemperature hroot).1 T.seed := by
    rw [state_val]
    exact raw_le_seed T hroot
  rcases grow_finite_seed_subset T htemperature hroot hconnected points
      hpoints hrootState hrootLeSeed with
    ⟨finish, hproduce, hfinishSeed, hcovered⟩
  have hseedFinish : Configuration.IsSubconfiguration T.seed finish.1 := by
    intro p tile hp
    have hpSupport : p ∈ T.seed.support := by
      simp [Configuration.support, hp]
    have hpPoints : p ∈ points := by
      simpa [points] using hpSupport
    exact (hcovered p hpPoints).trans hp
  have hfinish : finish = T.seedState := by
    apply Subtype.ext
    exact hfinishSeed.antisymm hseedFinish
  simpa [hfinish] using hproduce

/-! ## 3. The singleton-rooted system -/

/-- Reseed a temperature-one system at one occupied tile of its original
seed.  Glue physics, tile inventory, and temperature are definitionally
unchanged. -/
def system (T : System d Label) (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hroot : T.seed root = some rootTile) : System d Label :=
  T.reseed (state T htemperature hroot) (state_finite T htemperature hroot)

/-- Singleton rooting preserves the original glue physics definitionally. -/
@[simp]
theorem system_glue (T : System d Label) (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hroot : T.seed root = some rootTile) :
    (system T htemperature hroot).glue = T.glue := rfl

/-- Singleton rooting preserves the original finite tile inventory
definitionally. -/
@[simp]
theorem system_tileSet (T : System d Label) (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hroot : T.seed root = some rootTile) :
    (system T htemperature hroot).tileSet = T.tileSet := rfl

/-- Singleton rooting preserves the original temperature definitionally. -/
@[simp]
theorem system_temperature (T : System d Label)
    (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hroot : T.seed root = some rootTile) :
    (system T htemperature hroot).temperature = T.temperature := rfl

/-- The new distinguished seed is literally the advertised singleton raw
assembly. -/
@[simp]
theorem system_seed (T : System d Label) (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hroot : T.seed root = some rootTile) :
    (system T htemperature hroot).seed = raw root rootTile := rfl

/-- The singleton-rooted system remains at temperature one. -/
theorem system_temperatureOne (T : System d Label)
    (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hroot : T.seed root = some rootTile) :
    (system T htemperature hroot).TemperatureOne := by
  exact htemperature

/-- The state space of the singleton-rooted system is canonically equivalent
to the original state space, with the identity map on raw assemblies. -/
def stateEquiv (T : System d Label) (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hroot : T.seed root = some rootTile) :
    (system T htemperature hroot).State ≃ T.State :=
  Reseed.stateEquiv T (state T htemperature hroot)
    (state_finite T htemperature hroot)

/-- The singleton-root state equivalence leaves every raw assembly unchanged. -/
@[simp]
theorem stateEquiv_apply_val (T : System d Label)
    (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hroot : T.seed root = some rootTile)
    (assembly : (system T htemperature hroot).State) :
    (stateEquiv T htemperature hroot assembly).1 = assembly.1 := rfl

/-- The original seed, transported through the identity-on-assemblies state
equivalence, is a legal state of the singleton-rooted system. -/
def originalSeedState (T : System d Label)
    (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hroot : T.seed root = some rootTile) :
    (system T htemperature hroot).State :=
  Reseed.ofOriginalState T (state T htemperature hroot)
    (state_finite T htemperature hroot) T.seedState

/-- Transporting the original seed state does not alter its raw assembly. -/
@[simp]
theorem originalSeedState_val (T : System d Label)
    (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hroot : T.seed root = some rootTile) :
    (originalSeedState T htemperature hroot).1 = T.seed := rfl

/-- Reseeding the singleton-rooted presentation at the transported original
seed recovers the original system exactly.  The equality includes the glue
law, inventory, temperature, and raw seed; proof fields are identified by
proof irrelevance. -/
theorem reseed_originalSeed_eq (T : System d Label)
    (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hroot : T.seed root = some rootTile)
    (hfinite :
      (originalSeedState T htemperature hroot).1.support.Finite) :
    (system T htemperature hroot).reseed
      (originalSeedState T htemperature hroot) hfinite = T := by
  cases T
  rfl

/-- The singleton-rooted system finitely produces the transported original
seed state. -/
theorem system_finiteProduces_originalSeed (T : System d Label)
    (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hroot : T.seed root = some rootTile) :
    (system T htemperature hroot).FiniteProduces
      (system T htemperature hroot).seedState
      (originalSeedState T htemperature hroot) := by
  have htransport := Reseed.finiteProduces_ofOriginal T
    (state T htemperature hroot) (state_finite T htemperature hroot)
    (finiteProduces_seed T htemperature hroot)
  simpa [system, originalSeedState] using htransport

/-- Every finite temperature-one seed admits a singleton-rooted presentation
with identical physics and a finite history reconstructing the original seed.
The final equality is raw assembly equality, not merely support equality. -/
theorem exists_singleton_rooting (T : System d Label)
    (htemperature : T.TemperatureOne) :
    ∃ (root : Geometry.Position d)
        (rootTile : TileType d (GluePort Label))
        (hroot : T.seed root = some rootTile),
      let U := system T htemperature hroot
      let target := originalSeedState T htemperature hroot
      U.glue = T.glue ∧
        U.tileSet = T.tileSet ∧
          U.temperature = T.temperature ∧
            U.seed.support = {root} ∧
              target.1 = T.seed ∧
                U.FiniteProduces U.seedState target := by
  rcases T.seed_isAssembly.nonempty with ⟨root, hrootSupport⟩
  rcases exists_value_of_mem_support hrootSupport with ⟨rootTile, hroot⟩
  refine ⟨root, rootTile, hroot, rfl, rfl, rfl, ?_, rfl, ?_⟩
  · rw [system_seed, raw_support]
  · exact system_finiteProduces_originalSeed T htemperature hroot

end SingletonRoot
end System
end ATAM
end Tile


