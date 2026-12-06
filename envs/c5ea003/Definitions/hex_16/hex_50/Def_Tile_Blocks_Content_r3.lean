-- Prove2me | Definitions.hex_16.hex_50.Def_Tile_Blocks_Content_r3
-- name    : Tile_Blocks_Content_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-15T18:28:55.90537+00:00
-- url     : https://prove2.me/theorems/1650e77d-682b-4aa1-a6bb-d47d1a35453c
-- title:
--   Tile.Blocks.Content
-- statement:
--   Module `Tile.Blocks.Content` of the tile formalization, verbatim at repository commit `93b58c9d`, with project imports pointing at the sibling definition bundles and diagnostic commands removed. Republished under a new name because platform definitions are immutable and this module's text, or the text of something it imports, changed with the seed-interface repair (ERRATA F5: the seedBond field is deleted; the seed is indexed by its own boundary pattern).
-- source:
--   https://github.com/xiangyazi24/tile/blob/93b58c9d3cf643f7be65e6ca45b598d258fd5ec5/Tile/Blocks/Content.lean

import Definitions.hex_6e.hex_a3.Def_Tile_Blocks_Index_r3
import Definitions.hex_46.hex_36.Def_Tile_Assembly_GridConfiguration_r3
import Definitions.hex_df.hex_b9.Def_Tile_Assembly_Omega_r3
import Mathlib.Tactic.Ring

/-!
# Finite macroblock contents

A block content is a partial configuration on the finite offset type.  Block
extraction is merely precomposition with the Euclidean address equivalence;
it carries no decoding or tile-model semantics.
-/

namespace Tile
namespace Blocks

/-- The finite pattern visible inside one macroblock. -/
abbrev Content (d : ℕ) (scale : ℕ+) (payload : Type*) :=
  Configuration (Offset d scale) payload

/-- Extract one aligned finite macroblock from a physical configuration. -/
def extract {d : ℕ} {payload : Type*} (scale : ℕ+)
    (c : Configuration (Geometry.Position d) payload)
    (q : Geometry.Position d) : Content d scale payload := fun r =>
  c (cellOf scale q r)

@[simp]
theorem extract_apply {d : ℕ} {payload : Type*} (scale : ℕ+)
    (c : Configuration (Geometry.Position d) payload)
    (q : Geometry.Position d) (r : Offset d scale) :
    extract scale c q r = c (cellOf scale q r) := rfl

/-- Looking up a cell through its own block address recovers its physical
payload. -/
theorem extract_address {d : ℕ} {payload : Type*} (scale : ℕ+)
    (c : Configuration (Geometry.Position d) payload)
    (p : Geometry.Position d) :
    extract scale c (blockIndex scale p) (offset scale p) = c p := by
  rw [extract_apply, cellOf_address]

/-- Physical subconfiguration extension induces pointwise block-content
extension. -/
theorem extract_mono {d : ℕ} {payload : Type*} (scale : ℕ+)
    {small large : Configuration (Geometry.Position d) payload}
    (hsub : Configuration.IsSubconfiguration small large)
    (q : Geometry.Position d) :
    Configuration.IsSubconfiguration (extract scale small q)
      (extract scale large q) := by
  intro r value hvalue
  exact hsub (cellOf scale q r) value hvalue

/-- Two physical configurations that agree throughout a macroblock have the
same extracted block content. -/
theorem extract_eq_of_eq_on_cells {d : ℕ} {payload : Type*} (scale : ℕ+)
    (c c' : Configuration (Geometry.Position d) payload)
    (q : Geometry.Position d)
    (h : ∀ p ∈ cells scale q, c p = c' p) :
    extract scale c q = extract scale c' q := by
  funext r
  exact h (cellOf scale q r)
    ((mem_cells_iff scale q _).2 (blockIndex_cellOf scale q r))

/-- Placing a cell outside a macroblock leaves that block's extracted content
literally unchanged. -/
theorem extract_place_of_blockIndex_ne {d : ℕ} {payload : Type*}
    (scale : ℕ+) (c : Configuration (Geometry.Position d) payload)
    (p : Geometry.Position d) (value : payload) (q : Geometry.Position d)
    (hblock : blockIndex scale p ≠ q) :
    extract scale (c.place p value) q = extract scale c q := by
  funext offset
  rw [extract_apply, extract_apply]
  have hcell : cellOf scale q offset ≠ p := by
    intro heq
    apply hblock
    have hindex := congrArg (blockIndex scale) heq
    simpa using hindex.symm
  exact Configuration.place_of_ne c value hcell

/-- Moving a block index by `k` moves each of its cells by exactly the scaled
physical vector. -/
theorem cellOf_translate_block {d : ℕ} (scale : ℕ+)
    (k q : Geometry.Position d) (r : Offset d scale) :
    cellOf scale (Geometry.Position.translate k q) r =
      Geometry.Position.translate (scaleVector scale k) (cellOf scale q r) := by
  ext i
  simp only [cellOf, Geometry.Position.translate_apply, scaleVector]
  ring

/-- Block extraction is translation-covariant precisely for a physical shift
that is an exact multiple of the scale. -/
theorem extract_translate_scale {d : ℕ} {payload : Type*}
    (scale : ℕ+) (k q : Geometry.Position d)
    (c : Configuration (Geometry.Position d) payload) :
    extract scale (c.translate (scaleVector scale k))
        (Geometry.Position.translate k q) =
      extract scale c q := by
  funext r
  rw [extract_apply, cellOf_translate_block]
  exact Configuration.translate_apply (scaleVector scale k) c
    (cellOf scale q r)

/-- A block is nonempty exactly when the physical configuration occupies a
cell in its finite cell set. -/
theorem extract_support_nonempty_iff {d : ℕ} {payload : Type*}
    (scale : ℕ+) (c : Configuration (Geometry.Position d) payload)
    (q : Geometry.Position d) :
    (extract scale c q).support.Nonempty ↔
      ∃ p, p ∈ cells scale q ∧ p ∈ c.support := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨cellOf scale q r, ?_, ?_⟩
    · exact (mem_cells_iff scale q _).mpr (blockIndex_cellOf scale q r)
    · exact hr
  · rintro ⟨p, hpBlock, hpSupport⟩
    have hq : blockIndex scale p = q :=
      (mem_cells_iff scale q p).mp hpBlock
    refine ⟨offset scale p, ?_⟩
    change c (cellOf scale q (offset scale p)) ≠ none
    rw [← hq, cellOf_address]
    exact hpSupport

end Blocks

namespace Configuration.OmegaChain

/-- Every fixed macroblock of an immutable omega chain stabilizes exactly at
one finite stage.  This is the K9 finite-region theorem specialized through
the Euclidean block partition. -/
theorem extract_eventually_eq_limit
    {d : ℕ} {payload : Type*}
    (chain : Configuration.OmegaChain (Geometry.Position d) payload)
    (scale : ℕ+) (q : Geometry.Position d) :
    ∃ N, ∀ n, N ≤ n →
      Blocks.extract scale (chain.state n) q =
        Blocks.extract scale chain.limit q := by
  rcases chain.finite_eventually_eq_limit (Blocks.cells scale q) with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  funext r
  exact hN n hn (Blocks.cellOf scale q r)
    ((Blocks.mem_cells_iff scale q _).mpr
      (Blocks.blockIndex_cellOf scale q r))

end Configuration.OmegaChain
end Tile


