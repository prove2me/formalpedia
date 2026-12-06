-- Prove2me | Definitions.hex_4a.hex_69.Def_Tile_ATAM_LocalConsistency_r3
-- name    : Tile_ATAM_LocalConsistency_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-15T18:22:36.640746+00:00
-- url     : https://prove2.me/theorems/4a697826-6f11-448a-9c14-29abc9cfadd7
-- title:
--   Tile.ATAM.LocalConsistency
-- statement:
--   Module `Tile.ATAM.LocalConsistency` of the tile formalization, verbatim at repository commit `93b58c9d`, with project imports pointing at the sibling definition bundles and diagnostic commands removed. Republished under a new name because platform definitions are immutable and this module's text, or the text of something it imports, changed with the seed-interface repair (ERRATA F5: the seedBond field is deleted; the seed is indexed by its own boundary pattern).
-- source:
--   https://github.com/xiangyazi24/tile/blob/93b58c9d3cf643f7be65e6ca45b598d258fd5ec5/Tile/ATAM/LocalConsistency.lean

import Definitions.hex_31.hex_2f.Def_Tile_ATAM_Terminal_r3

/-!
# Local consistency

Doty et al.'s locally consistent class combines two independent restrictions:
every producible attachment binds with exactly the temperature, and no
producible assembly contains a glue mismatch.  Neither restriction is part of
the standard aTAM transition rule.

The equality-based mismatch predicate below is deliberately specific to
standard `GluePort` systems.  The generic interaction-law substrate remains
unchanged, so future models can supply their own contact-compatibility notion.
-/

namespace Tile
namespace ATAM

/-- Every pair of occupied face-neighbors exposes equal standard glue ports.
This is stronger and cleaner than merely saying that unequal positive glues
do not contribute a bond: local consistency forbids the unequal contact. -/
def NoGlueMismatches {d : ℕ} {Label : Type*}
    (assembly : RawAssembly d (GluePort Label)) : Prop :=
  ∀ p direction first second,
    assembly p = some first →
      assembly (Geometry.Position.translate direction.step p) = some second →
        first direction = second direction.opposite

/-- Replacing one cell by a tile whose ports agree with every old occupied
neighbor preserves mismatch-freedom.  The reverse-contact branch is derived
from the opposite lattice direction rather than treated as a second visual
case. -/
theorem NoGlueMismatches.place {d : ℕ} {Label : Type*}
    {assembly : RawAssembly d (GluePort Label)} {p : Geometry.Position d}
    {placed : TileType d (GluePort Label)}
    (hold : NoGlueMismatches assembly)
    (hcontacts : ∀ direction neighbor,
      assembly (Geometry.Position.translate direction.step p) = some neighbor →
        placed direction = neighbor direction.opposite) :
    NoGlueMismatches (assembly.place p placed) := by
  intro q direction first second hfirst hsecond
  by_cases hqp : q = p
  · subst q
    have hfirstPlaced : first = placed :=
      Configuration.value_unique hfirst (Configuration.place_same _ _ _)
    subst first
    have hneighborNe :
        Geometry.Position.translate direction.step p ≠ p :=
      (Geometry.Adjacent.ne (Geometry.Adjacent.of_step p direction)).symm
    rw [Configuration.place_of_ne _ _ hneighborNe] at hsecond
    exact hcontacts direction second hsecond
  · rw [Configuration.place_of_ne _ _ hqp] at hfirst
    by_cases hneighbor :
        Geometry.Position.translate direction.step q = p
    · have hsecondPlaced : second = placed := by
        have hplaced : assembly.place p placed
            (Geometry.Position.translate direction.step q) = some placed := by
          rw [hneighbor]
          exact Configuration.place_same _ _ _
        exact Configuration.value_unique hsecond hplaced
      subst second
      have hreverse :
          Geometry.Position.translate direction.opposite.step p = q := by
        rw [← hneighbor]
        simp
      have hq : assembly
          (Geometry.Position.translate direction.opposite.step p) =
          some first := by
        rw [hreverse]
        exact hfirst
      have hmatch := hcontacts direction.opposite first hq
      simpa using hmatch.symm
    · rw [Configuration.place_of_ne _ _ hneighbor] at hsecond
      exact hold q direction first second hfirst hsecond

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Every enabled attachment from a producible state has no excess initial
binding strength. -/
def ExactThresholdGrowth (S : System d Label) : Prop :=
  ∀ state, S.Producible state → ∀ p tile,
    S.CanAttach state p tile →
      attachmentStrength S.glue.interactionLaw state.1 p tile = S.temperature

/-- No finite or omega producible assembly contains a standard-glue
mismatch. -/
def ProduciblyMismatchFree (S : System d Label) : Prop :=
  ∀ state, S.Producible state → NoGlueMismatches state.1

/-- The natural temperature-parametric form of the class cited by Meunier et
al.; the cited construction specializes it to temperature two. -/
def LocallyConsistent (S : System d Label) : Prop :=
  S.ExactThresholdGrowth ∧ S.ProduciblyMismatchFree

end System
end ATAM
end Tile


