-- Prove2me | Definitions.hex_7d.hex_7b.Def_Tile_ATAM_System_r3
-- name    : Tile_ATAM_System_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-15T17:03:57.112161+00:00
-- url     : https://prove2.me/theorems/7d7b45b0-7bb6-4d8a-bf45-e38d89311653
-- title:
--   Tile.ATAM.System
-- statement:
--   Module `Tile.ATAM.System` of the tile formalization, verbatim at repository commit `93b58c9d`, with project imports pointing at the sibling definition bundles and diagnostic commands removed. Republished under a new name because platform definitions are immutable and this module's text, or the text of something it imports, changed with the seed-interface repair (ERRATA F5: the seedBond field is deleted; the seed is indexed by its own boundary pattern).
-- source:
--   https://github.com/xiangyazi24/tile/blob/93b58c9d3cf643f7be65e6ca45b598d258fd5ec5/Tile/ATAM/System.lean

import Definitions.hex_54.hex_52.Def_Tile_ATAM_OneCell_r3
import Definitions.hex_9f.hex_95.Def_Tile_Model_Dynamics
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Standard abstract Tile Assembly Systems

This module encodes the source triple `(T, σ, τ)` from Meunier et al., Section
2.2 (paper p. 10): a finite fixed-orientation tile inventory, a finite stable
seed assembly at absolute coordinates, and a positive temperature. One-step
production is the paper-facing global relation between legal stable assemblies
that adds exactly one fresh inventory tile. Its local-threshold
characterization is proved separately.
-/

namespace Tile
namespace ATAM

/-- Every occupied payload belongs to a specified finite inventory. -/
def UsesOnly {ι α : Type*} [DecidableEq α] (inventory : Finset α)
    (c : Configuration ι α) : Prop :=
  ∀ p tile, c p = some tile → tile ∈ inventory

/-- A standard aTAM system over glue identities `Label`. -/
structure System (d : ℕ) (Label : Type*) [DecidableEq Label] where
  glue : GluePhysics Label
  tileSet : Finset (TileType d (GluePort Label))
  seed : RawAssembly d (GluePort Label)
  temperature : ℕ
  temperature_pos : 0 < temperature
  seed_finite : seed.support.Finite
  seed_isAssembly : IsAssembly seed
  seed_usesOnly : UsesOnly tileSet seed
  seed_stable : Stable temperature glue.interactionLaw seed

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A legal assembly state uses the inventory and satisfies the source's
assembly and stability predicates. -/
def IsLegalAssembly (S : System d Label)
    (assembly : RawAssembly d (GluePort Label)) : Prop :=
  UsesOnly S.tileSet assembly ∧
    IsAssembly assembly ∧
      Stable S.temperature S.glue.interactionLaw assembly

/-- The state space on which the paper's production relation lives. -/
abbrev State (S : System d Label) :=
  {assembly : RawAssembly d (GluePort Label) // S.IsLegalAssembly assembly}

/-- The seed packaged as a legal system state. -/
def seedState (S : System d Label) : S.State :=
  ⟨S.seed, S.seed_usesOnly, S.seed_isAssembly, S.seed_stable⟩

/-- The larger raw assembly is obtained by adding one fresh inventory tile. -/
def AddsOne (S : System d Label)
    (before after : RawAssembly d (GluePort Label)) : Prop :=
  ∃ p tile, tile ∈ S.tileSet ∧
    Configuration.Vacant before p ∧
      after = before.place p tile

/-- Source-facing one-tile production between legal stable assemblies. -/
def OneStep (S : System d Label) (before after : S.State) : Prop :=
  S.AddsOne before.1 after.1

/-- The generic dynamics instance induced by standard one-tile aTAM growth. -/
def dynamics (S : System d Label) : Model.Dynamics S.State where
  step := S.OneStep

/-- Zero or more standard aTAM one-tile steps in a finite history.  The full
paper-facing production relation, which also admits omega results, is defined
in `Tile.ATAM.Sequence` once the pointwise limit has been constructed. -/
def FiniteProduces (S : System d Label) : S.State → S.State → Prop :=
  S.dynamics.FiniteProduces

/-- The literature's numeric name for the noncooperative model class. -/
def TemperatureOne (S : System d Label) : Prop := S.temperature = 1

/-- Source-facing terminology: all three target papers call temperature one
“noncooperative.” This is intentionally not the converse of the semantic
absence of cooperative events in arbitrary encodings. -/
abbrev PaperNoncooperative (S : System d Label) : Prop := S.TemperatureOne

theorem seed_finitelyProduces_self (S : System d Label) :
    S.FiniteProduces S.seedState S.seedState :=
  S.dynamics.produces_refl S.seedState

/-- A finite one-tile history preserves finiteness of support.  This is a
property of standard aTAM growth, not of the model-neutral dynamics layer. -/
theorem FiniteProduces.finite_support (S : System d Label)
    {before after : S.State} (hproduces : S.FiniteProduces before after)
    (hbefore : before.1.support.Finite) : after.1.support.Finite := by
  change Relation.ReflTransGen S.OneStep before after at hproduces
  induction hproduces with
  | refl => exact hbefore
  | @tail middle finish hprefix hstep ih =>
      rcases hstep with ⟨p, tile, _htile, _hfree, hfinish⟩
      rw [hfinish, Configuration.support_place]
      exact ih.insert p

/-- Every finite production from the fixed finite seed has finite support. -/
theorem FiniteProduces.finite_support_of_seed (S : System d Label)
    {after : S.State} (hproduces : S.FiniteProduces S.seedState after) :
    after.1.support.Finite :=
  hproduces.finite_support S S.seed_finite

/-- A source one-step really preserves the predecessor and changes only its
one advertised fresh location. -/
theorem OneStep.isSubconfiguration (S : System d Label)
    {before after : S.State} (h : S.OneStep before after) :
    Configuration.IsSubconfiguration before.1 after.1 := by
  rcases h with ⟨p, tile, _, hfree, hafter⟩
  rw [hafter]
  exact Configuration.isSubconfiguration_place hfree

/-- Adding an inventory tile preserves the inventory condition. -/
theorem usesOnly_place {inventory : Finset (TileType d (GluePort Label))}
    {assembly : RawAssembly d (GluePort Label)}
    (huses : UsesOnly inventory assembly) {p : Geometry.Position d}
    {tile : TileType d (GluePort Label)} (htile : tile ∈ inventory) :
    UsesOnly inventory (assembly.place p tile) := by
  intro q candidate hcandidate
  by_cases hqp : q = p
  · subst q
    have heq : tile = candidate := by
      exact Option.some.inj ((Configuration.place_same assembly p tile).symm.trans hcandidate)
    simpa [heq] using htile
  · apply huses q candidate
    simpa [Configuration.place, hqp] using hcandidate

/-- Inventory membership plus the finite local threshold test. -/
def CanAttach (S : System d Label) (before : S.State)
    (p : Geometry.Position d) (tile : TileType d (GluePort Label)) : Prop :=
  tile ∈ S.tileSet ∧
    EnabledAt S.temperature S.glue.interactionLaw before.1 p tile

/-- Package a locally enabled fresh placement as a legal global system state.
The proof uses the stable one-cell extension theorem, not a redefinition of
global stability. -/
def attachState (S : System d Label) (before : S.State)
    (p : Geometry.Position d) (tile : TileType d (GluePort Label))
    (h : S.CanAttach before p tile) : S.State := by
  rcases h with ⟨htile, hfree, hstrength⟩
  refine ⟨before.1.place p tile, ?_⟩
  refine ⟨usesOnly_place before.2.1 htile, ?_, ?_⟩
  · apply before.2.2.1.place_of_attachmentStrength p tile
    exact S.temperature_pos.trans_le hstrength
  · exact (stable_place_iff_attachmentStrength
      before.2.2.2 before.2.2.1.nonempty hfree).mpr hstrength

@[simp]
theorem attachState_val (S : System d Label) (before : S.State)
    (p : Geometry.Position d) (tile : TileType d (GluePort Label))
    (h : S.CanAttach before p tile) :
    (S.attachState before p tile h).1 = before.1.place p tile := by
  rcases h with ⟨htile, hfree, hstrength⟩
  rfl

/-- Every locally enabled inventory placement is a source-facing one-step. -/
theorem canAttach_oneStep (S : System d Label) (before : S.State)
    (p : Geometry.Position d) (tile : TileType d (GluePort Label))
    (h : S.CanAttach before p tile) :
    S.OneStep before (S.attachState before p tile h) := by
  exact ⟨p, tile, h.1, h.2.1, S.attachState_val before p tile h⟩

/-- Every source-facing global one-step satisfies the local threshold test at
its unique added cell. -/
theorem OneStep.exists_canAttach (S : System d Label)
    {before after : S.State} (h : S.OneStep before after) :
    ∃ p tile, S.CanAttach before p tile := by
  rcases h with ⟨p, tile, htile, hfree, hafter⟩
  refine ⟨p, tile, htile, hfree, ?_⟩
  apply (stable_place_iff_attachmentStrength
    before.2.2.2 before.2.2.1.nonempty hfree).mp
  rw [← hafter]
  exact after.2.2.2

/-- Exact local/global normal form for the paper's stable one-tile relation. -/
theorem oneStep_iff_exists_canAttach (S : System d Label)
    (before after : S.State) :
    S.OneStep before after ↔
      ∃ p tile, ∃ h : S.CanAttach before p tile,
        after = S.attachState before p tile h := by
  constructor
  · intro hstep
    rcases hstep with ⟨p, tile, htile, hfree, hafter⟩
    have hstrength :
        S.temperature ≤ attachmentStrength S.glue.interactionLaw before.1 p tile := by
      apply (stable_place_iff_attachmentStrength
        before.2.2.2 before.2.2.1.nonempty hfree).mp
      rw [← hafter]
      exact after.2.2.2
    let hattach : S.CanAttach before p tile := ⟨htile, hfree, hstrength⟩
    refine ⟨p, tile, hattach, ?_⟩
    apply Subtype.ext
    rw [S.attachState_val before p tile hattach]
    exact hafter
  · rintro ⟨p, tile, hattach, rfl⟩
    exact S.canAttach_oneStep before p tile hattach

end System
end ATAM
end Tile


