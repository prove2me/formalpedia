-- Prove2me | Definitions.hex_c6.hex_d8.Def_Tile_ATAM_Reseed_r3
-- name    : Tile_ATAM_Reseed_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-15T17:10:53.513477+00:00
-- url     : https://prove2.me/theorems/c6d81f81-0666-48db-9d97-c40415120937
-- title:
--   Tile.ATAM.Reseed
-- statement:
--   Module `Tile.ATAM.Reseed` of the tile formalization, verbatim at repository commit `93b58c9d`, with project imports pointing at the sibling definition bundles and diagnostic commands removed. Republished under a new name because platform definitions are immutable and this module's text, or the text of something it imports, changed with the seed-interface repair (ERRATA F5: the seedBond field is deleted; the seed is indexed by its own boundary pattern).
-- source:
--   https://github.com/xiangyazi24/tile/blob/93b58c9d3cf643f7be65e6ca45b598d258fd5ec5/Tile/ATAM/Reseed.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Definitions.hex_5d.hex_07.Def_Tile_ATAM_Transitivity_r3

/-!
# Changing the distinguished seed of an aTAM system

This module freezes an already legal finite state as the seed of a new system
without changing the glue physics, tile inventory, temperature, or one-tile
dynamics.  It then proves that the new system's production theory is exactly
the tail production theory of the original system.

The construction is deliberately semantic rather than syntactic: states of
the two systems carry propositionally different legality certificates, so the
module supplies an explicit state equivalence and transports finite runs,
omega runs, producibility, and terminality through it.
-/

namespace Tile
namespace ATAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-! ## 1. The reseeded system and its state equivalence -/

/-- Replace the distinguished seed by a finite legal state, leaving every
other component of the tile assembly system unchanged. -/
def reseed (S : System d Label) (newSeed : S.State)
    (hfinite : newSeed.1.support.Finite) : System d Label where
  glue := S.glue
  tileSet := S.tileSet
  seed := newSeed.1
  temperature := S.temperature
  temperature_pos := S.temperature_pos
  seed_finite := hfinite
  seed_isAssembly := newSeed.2.2.1
  seed_usesOnly := newSeed.2.1
  seed_stable := newSeed.2.2.2

namespace Reseed

variable (S : System d Label) (newSeed : S.State)
  (hfinite : newSeed.1.support.Finite)

/-- Regard a state of the reseeded system as a state of the original system.
The raw assembly is unchanged. -/
def toOriginalState (state : (S.reseed newSeed hfinite).State) : S.State :=
  ⟨state.1, state.2⟩

/-- Regard a state of the original system as a state of the reseeded system.
The raw assembly is unchanged. -/
def ofOriginalState (state : S.State) : (S.reseed newSeed hfinite).State :=
  ⟨state.1, state.2⟩

@[simp]
theorem toOriginalState_val (state : (S.reseed newSeed hfinite).State) :
    (toOriginalState S newSeed hfinite state).1 = state.1 := rfl

@[simp]
theorem ofOriginalState_val (state : S.State) :
    (ofOriginalState S newSeed hfinite state).1 = state.1 := rfl

@[simp]
theorem toOriginalState_ofOriginalState (state : S.State) :
    toOriginalState S newSeed hfinite
      (ofOriginalState S newSeed hfinite state) = state := by
  apply Subtype.ext
  rfl

@[simp]
theorem ofOriginalState_toOriginalState
    (state : (S.reseed newSeed hfinite).State) :
    ofOriginalState S newSeed hfinite
      (toOriginalState S newSeed hfinite state) = state := by
  apply Subtype.ext
  rfl

/-- The legal state spaces before and after reseeding are canonically
equivalent, with the identity map on raw assemblies. -/
def stateEquiv : (S.reseed newSeed hfinite).State ≃ S.State where
  toFun := toOriginalState S newSeed hfinite
  invFun := ofOriginalState S newSeed hfinite
  left_inv := ofOriginalState_toOriginalState S newSeed hfinite
  right_inv := toOriginalState_ofOriginalState S newSeed hfinite

@[simp]
theorem toOriginalState_seedState :
    toOriginalState S newSeed hfinite
      (S.reseed newSeed hfinite).seedState = newSeed := by
  apply Subtype.ext
  rfl

@[simp]
theorem ofOriginalState_newSeed :
    ofOriginalState S newSeed hfinite newSeed =
      (S.reseed newSeed hfinite).seedState := by
  apply Subtype.ext
  rfl

/-! ## 2. Local and finite dynamics are unchanged -/

/-- Reseeding does not change whether a tile can attach at a state. -/
@[simp]
theorem canAttach_iff (state : (S.reseed newSeed hfinite).State)
    (p : Geometry.Position d) (tile : TileType d (GluePort Label)) :
    (S.reseed newSeed hfinite).CanAttach state p tile ↔
      S.CanAttach (toOriginalState S newSeed hfinite state) p tile :=
  Iff.rfl

/-- The inverse state embedding also preserves local attachment exactly. -/
@[simp]
theorem canAttach_ofOriginalState_iff (state : S.State)
    (p : Geometry.Position d) (tile : TileType d (GluePort Label)) :
    (S.reseed newSeed hfinite).CanAttach
        (ofOriginalState S newSeed hfinite state) p tile ↔
      S.CanAttach state p tile :=
  Iff.rfl

/-- One-step production is invariant under the canonical state equivalence. -/
@[simp]
theorem oneStep_iff (before after : (S.reseed newSeed hfinite).State) :
    (S.reseed newSeed hfinite).OneStep before after ↔
      S.OneStep (toOriginalState S newSeed hfinite before)
        (toOriginalState S newSeed hfinite after) :=
  Iff.rfl

/-- One-step production is also preserved by the inverse state embedding. -/
@[simp]
theorem oneStep_ofOriginalState_iff (before after : S.State) :
    (S.reseed newSeed hfinite).OneStep
        (ofOriginalState S newSeed hfinite before)
        (ofOriginalState S newSeed hfinite after) ↔
      S.OneStep before after :=
  Iff.rfl

/-- Transport a finite production of the reseeded system to the original
system without changing any raw assembly. -/
theorem finiteProduces_toOriginal
    {before after : (S.reseed newSeed hfinite).State}
    (h : (S.reseed newSeed hfinite).FiniteProduces before after) :
    S.FiniteProduces (toOriginalState S newSeed hfinite before)
      (toOriginalState S newSeed hfinite after) := by
  change Relation.ReflTransGen (S.reseed newSeed hfinite).OneStep before after at h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail middle finish hprefix hstep ih =>
      exact ih.tail ((oneStep_iff S newSeed hfinite middle finish).mp hstep)

/-- Transport an original finite production into the reseeded system. -/
theorem finiteProduces_ofOriginal
    {before after : S.State} (h : S.FiniteProduces before after) :
    (S.reseed newSeed hfinite).FiniteProduces
      (ofOriginalState S newSeed hfinite before)
      (ofOriginalState S newSeed hfinite after) := by
  change Relation.ReflTransGen S.OneStep before after at h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail middle finish hprefix hstep ih =>
      exact ih.tail
        ((oneStep_ofOriginalState_iff S newSeed hfinite middle finish).mpr hstep)

/-! ## 3. Omega dynamics and pointwise limits -/

/-- Transport an omega trajectory of the reseeded system to the original
system, stage for stage. -/
def omegaToOriginal {initial : (S.reseed newSeed hfinite).State}
    (run : (S.reseed newSeed hfinite).OmegaSequence initial) :
    S.OmegaSequence (toOriginalState S newSeed hfinite initial) where
  state n := toOriginalState S newSeed hfinite (run.state n)
  start := congrArg (toOriginalState S newSeed hfinite) run.start
  step n := (oneStep_iff S newSeed hfinite _ _).mp (run.step n)

/-- Transport an original omega trajectory into the reseeded system, stage
for stage. -/
def omegaOfOriginal {initial : S.State} (run : S.OmegaSequence initial) :
    (S.reseed newSeed hfinite).OmegaSequence
      (ofOriginalState S newSeed hfinite initial) where
  state n := ofOriginalState S newSeed hfinite (run.state n)
  start := congrArg (ofOriginalState S newSeed hfinite) run.start
  step n := (oneStep_ofOriginalState_iff S newSeed hfinite _ _).mpr (run.step n)

@[simp]
theorem omegaToOriginal_state_val
    {initial : (S.reseed newSeed hfinite).State}
    (run : (S.reseed newSeed hfinite).OmegaSequence initial) (n : ℕ) :
    ((omegaToOriginal S newSeed hfinite run).state n).1 = (run.state n).1 := rfl

@[simp]
theorem omegaOfOriginal_state_val {initial : S.State}
    (run : S.OmegaSequence initial) (n : ℕ) :
    ((omegaOfOriginal S newSeed hfinite run).state n).1 = (run.state n).1 := rfl

/-- Transporting an omega trajectory to the original system preserves its
pointwise-union raw result. -/
theorem omegaToOriginal_limitRaw
    {initial : (S.reseed newSeed hfinite).State}
    (run : (S.reseed newSeed hfinite).OmegaSequence initial) :
    (omegaToOriginal S newSeed hfinite run).limitRaw S =
      run.limitRaw (S.reseed newSeed hfinite) := rfl

/-- Transporting an original omega trajectory into the reseeded system
preserves its pointwise-union raw result. -/
theorem omegaOfOriginal_limitRaw {initial : S.State}
    (run : S.OmegaSequence initial) :
    (omegaOfOriginal S newSeed hfinite run).limitRaw
        (S.reseed newSeed hfinite) = run.limitRaw S := rfl

/-- The legal limit state commutes with transport to the original system. -/
theorem omegaToOriginal_limitState
    {initial : (S.reseed newSeed hfinite).State}
    (run : (S.reseed newSeed hfinite).OmegaSequence initial) :
    toOriginalState S newSeed hfinite
        (run.limitState (S.reseed newSeed hfinite)) =
      (omegaToOriginal S newSeed hfinite run).limitState S := by
  apply Subtype.ext
  exact (omegaToOriginal_limitRaw S newSeed hfinite run).symm

/-- The legal limit state commutes with transport into the reseeded system. -/
theorem omegaOfOriginal_limitState {initial : S.State}
    (run : S.OmegaSequence initial) :
    ofOriginalState S newSeed hfinite (run.limitState S) =
      (omegaOfOriginal S newSeed hfinite run).limitState
        (S.reseed newSeed hfinite) := by
  apply Subtype.ext
  exact (omegaOfOriginal_limitRaw S newSeed hfinite run).symm

/-- Transport an omega production of the reseeded system to the original
system. -/
theorem omegaProduces_toOriginal
    {before after : (S.reseed newSeed hfinite).State}
    (h : (S.reseed newSeed hfinite).OmegaProduces before after) :
    S.OmegaProduces (toOriginalState S newSeed hfinite before)
      (toOriginalState S newSeed hfinite after) := by
  rcases h with ⟨run, hfinish⟩
  refine ⟨omegaToOriginal S newSeed hfinite run, ?_⟩
  calc
    (omegaToOriginal S newSeed hfinite run).limitState S =
        toOriginalState S newSeed hfinite
          (run.limitState (S.reseed newSeed hfinite)) :=
      (omegaToOriginal_limitState S newSeed hfinite run).symm
    _ = toOriginalState S newSeed hfinite after :=
      congrArg (toOriginalState S newSeed hfinite) hfinish

/-- Transport an original omega production into the reseeded system. -/
theorem omegaProduces_ofOriginal {before after : S.State}
    (h : S.OmegaProduces before after) :
    (S.reseed newSeed hfinite).OmegaProduces
      (ofOriginalState S newSeed hfinite before)
      (ofOriginalState S newSeed hfinite after) := by
  rcases h with ⟨run, hfinish⟩
  refine ⟨omegaOfOriginal S newSeed hfinite run, ?_⟩
  calc
    (omegaOfOriginal S newSeed hfinite run).limitState
          (S.reseed newSeed hfinite) =
        ofOriginalState S newSeed hfinite (run.limitState S) :=
      (omegaOfOriginal_limitState S newSeed hfinite run).symm
    _ = ofOriginalState S newSeed hfinite after :=
      congrArg (ofOriginalState S newSeed hfinite) hfinish

/-! ## 4. Tail production, producibility, and terminality -/

/-- Finite-or-omega production is invariant under transport from the reseeded
system to the original system. -/
theorem produces_toOriginal
    {before after : (S.reseed newSeed hfinite).State}
    (h : (S.reseed newSeed hfinite).Produces before after) :
    S.Produces (toOriginalState S newSeed hfinite before)
      (toOriginalState S newSeed hfinite after) := by
  rcases h with hfiniteRun | homega
  · exact Or.inl (finiteProduces_toOriginal S newSeed hfinite hfiniteRun)
  · exact Or.inr (omegaProduces_toOriginal S newSeed hfinite homega)

/-- Finite-or-omega production is invariant under transport into the reseeded
system. -/
theorem produces_ofOriginal {before after : S.State}
    (h : S.Produces before after) :
    (S.reseed newSeed hfinite).Produces
      (ofOriginalState S newSeed hfinite before)
      (ofOriginalState S newSeed hfinite after) := by
  rcases h with hfiniteRun | homega
  · exact Or.inl (finiteProduces_ofOriginal S newSeed hfinite hfiniteRun)
  · exact Or.inr (omegaProduces_ofOriginal S newSeed hfinite homega)

/-- A state is producible after reseeding exactly when its original-system
image is producible from the new seed. -/
theorem producible_iff_tailProduces
    (state : (S.reseed newSeed hfinite).State) :
    (S.reseed newSeed hfinite).Producible state ↔
      S.Produces newSeed (toOriginalState S newSeed hfinite state) := by
  constructor
  · intro h
    simpa using produces_toOriginal S newSeed hfinite h
  · intro h
    have htransport := produces_ofOriginal S newSeed hfinite h
    change (S.reseed newSeed hfinite).Produces
      (S.reseed newSeed hfinite).seedState state
    simpa using htransport

/-- If the replacement seed was producible originally, every state producible
after reseeding remains producible in the original system. -/
theorem producible_to_original
    (hnewSeed : S.Producible newSeed)
    {state : (S.reseed newSeed hfinite).State}
    (hstate : (S.reseed newSeed hfinite).Producible state) :
    S.Producible (toOriginalState S newSeed hfinite state) := by
  exact hnewSeed.trans S
    ((producible_iff_tailProduces S newSeed hfinite state).mp hstate)

/-- Terminality is unchanged by reseeding because the local attachment
relation and inventory are unchanged. -/
theorem terminal_iff (state : (S.reseed newSeed hfinite).State) :
    (S.reseed newSeed hfinite).Terminal state ↔
      S.Terminal (toOriginalState S newSeed hfinite state) := by
  rw [(S.reseed newSeed hfinite).terminal_iff_no_canAttach,
    S.terminal_iff_no_canAttach]
  constructor
  · intro h p tile hattach
    exact h p tile ((canAttach_iff S newSeed hfinite state p tile).mpr hattach)
  · intro h p tile hattach
    exact h p tile ((canAttach_iff S newSeed hfinite state p tile).mp hattach)

end Reseed
end System
end ATAM
end Tile


