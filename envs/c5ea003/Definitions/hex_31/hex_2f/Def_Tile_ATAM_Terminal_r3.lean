-- Prove2me | Definitions.hex_31.hex_2f.Def_Tile_ATAM_Terminal_r3
-- name    : Tile_ATAM_Terminal_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-15T17:09:05.860483+00:00
-- url     : https://prove2.me/theorems/312f5683-5ff2-4e0a-a9b2-0f1052d4bdd4
-- title:
--   Tile.ATAM.Terminal
-- statement:
--   Module `Tile.ATAM.Terminal` of the tile formalization, verbatim at repository commit `93b58c9d`, with project imports pointing at the sibling definition bundles and diagnostic commands removed. Republished under a new name because platform definitions are immutable and this module's text, or the text of something it imports, changed with the seed-interface repair (ERRATA F5: the seedBond field is deleted; the seed is indexed by its own boundary pattern).
-- source:
--   https://github.com/xiangyazi24/tile/blob/93b58c9d3cf643f7be65e6ca45b598d258fd5ec5/Tile/ATAM/Terminal.lean

import Definitions.hex_d1.hex_b9.Def_Tile_ATAM_Sequence_r3

/-!
# Producibility, frontier, and terminality

These are the remaining source notions from Section 2.2.  A legal state is
producible when the fixed seed reaches it by the paper's finite-or-omega
production relation.  Its frontier contains exactly positions with an
inventory tile satisfying the local threshold test.  Since states already
carry stability, terminality is precisely absence of an outgoing one-tile
step.
-/

namespace Tile
namespace ATAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A legal state reached from the fixed anchored seed by finite or omega
growth. -/
def Producible (S : System d Label) (assembly : S.State) : Prop :=
  S.Produces S.seedState assembly

/-- Empty positions at which at least one inventory tile can legally attach. -/
def frontier (S : System d Label) (assembly : S.State) :
    Set (Geometry.Position d) :=
  {p | ∃ tile, S.CanAttach assembly p tile}

/-- Frontier restricted to one fixed tile type. -/
def tileFrontier (S : System d Label) (assembly : S.State)
    (tile : TileType d (GluePort Label)) : Set (Geometry.Position d) :=
  {p | S.CanAttach assembly p tile}

/-- A legal state with no outgoing one-tile production. -/
def Terminal (S : System d Label) (assembly : S.State) : Prop :=
  S.dynamics.Terminal assembly

@[simp]
theorem mem_frontier_iff (S : System d Label) (assembly : S.State)
    (p : Geometry.Position d) :
    p ∈ S.frontier assembly ↔ ∃ tile, S.CanAttach assembly p tile :=
  Iff.rfl

@[simp]
theorem mem_tileFrontier_iff (S : System d Label) (assembly : S.State)
    (tile : TileType d (GluePort Label)) (p : Geometry.Position d) :
    p ∈ S.tileFrontier assembly tile ↔ S.CanAttach assembly p tile :=
  Iff.rfl

theorem seed_producible (S : System d Label) :
    S.Producible S.seedState :=
  S.seed_produces_self

/-- Source terminality is equivalent to failure of every local attachment
candidate. -/
theorem terminal_iff_no_canAttach (S : System d Label)
    (assembly : S.State) :
    S.Terminal assembly ↔
      ∀ p tile, ¬S.CanAttach assembly p tile := by
  constructor
  · intro hterminal p tile hattach
    exact hterminal (S.attachState assembly p tile hattach)
      (S.canAttach_oneStep assembly p tile hattach)
  · intro hnone after hstep
    rcases hstep.exists_canAttach S with ⟨p, tile, hattach⟩
    exact hnone p tile hattach

/-- The local frontier definition and transition-system terminality coincide
exactly. -/
theorem terminal_iff_frontier_eq_empty (S : System d Label)
    (assembly : S.State) :
    S.Terminal assembly ↔ S.frontier assembly = ∅ := by
  rw [S.terminal_iff_no_canAttach]
  constructor
  · intro hnone
    ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨tile, hattach⟩
    exact hnone p tile hattach
  · intro hempty p tile hattach
    have hp : p ∈ S.frontier assembly := ⟨tile, hattach⟩
    rw [hempty] at hp
    exact hp.elim

/-- A terminal state has no proper finite descendant: any finite production
starting there is the reflexive production. -/
theorem Terminal.eq_of_finiteProduces (S : System d Label)
    {before after : S.State} (hterminal : S.Terminal before)
    (hproduces : S.FiniteProduces before after) : after = before := by
  change Relation.ReflTransGen S.OneStep before after at hproduces
  induction hproduces with
  | refl => rfl
  | @tail middle finish hprefix hstep ih =>
      rw [ih] at hstep
      exact (hterminal finish hstep).elim

/-- A terminal state has no proper finite-or-omega descendant.  In the omega
case the very first required transition contradicts terminality. -/
theorem Terminal.eq_of_produces (S : System d Label)
    {before after : S.State} (hterminal : S.Terminal before)
    (hproduces : S.Produces before after) : after = before := by
  rcases hproduces with hfinite | homega
  · exact hterminal.eq_of_finiteProduces S hfinite
  · rcases homega with ⟨run, _hresult⟩
    have hstep := run.step 0
    rw [run.start] at hstep
    exact (hterminal (run.state 1) hstep).elim

/-- Every tile-specific frontier is contained in the undifferentiated
frontier. -/
theorem tileFrontier_subset_frontier (S : System d Label)
    (assembly : S.State) (tile : TileType d (GluePort Label)) :
    S.tileFrontier assembly tile ⊆ S.frontier assembly := by
  intro p hp
  exact ⟨tile, hp⟩

end System
end ATAM
end Tile


