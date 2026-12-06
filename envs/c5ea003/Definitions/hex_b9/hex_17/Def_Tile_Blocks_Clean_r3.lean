-- Prove2me | Definitions.hex_b9.hex_17.Def_Tile_Blocks_Clean_r3
-- name    : Tile_Blocks_Clean_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-15T18:30:44.477819+00:00
-- url     : https://prove2.me/theorems/b9176c68-f1b9-46b8-9cce-e9a5a963d3eb
-- title:
--   Tile.Blocks.Clean
-- statement:
--   Module `Tile.Blocks.Clean` of the tile formalization, verbatim at repository commit `93b58c9d`, with project imports pointing at the sibling definition bundles and diagnostic commands removed. Republished under a new name because platform definitions are immutable and this module's text, or the text of something it imports, changed with the seed-interface repair (ERRATA F5: the seedBond field is deleted; the seed is indexed by its own boundary pattern).
-- source:
--   https://github.com/xiangyazi24/tile/blob/93b58c9d3cf643f7be65e6ca45b598d258fd5ec5/Tile/Blocks/Clean.lean

import Definitions.hex_1e.hex_8b.Def_Tile_Blocks_Representation_r3
import Definitions.hex_bc.hex_82.Def_Tile_Geometry_Manhattan_r3
import Mathlib.Data.Fintype.Order

/-!
# Clean macroblock support and face-neighbor fuzz

Clean mapping is stated in the full simulator macrogrid.  A nonempty block is
allowed only at a represented block or one simulator-grid face away from one.
Projection is never used to measure distance: doing so would collapse remote
off-slice blocks onto the represented plane.

The only exception is the literal origin-pinned case from page 11: every
nonempty block lies at macroblock index zero.  This is a global disjunction,
not a recursive source of fuzz.
-/

namespace Tile
namespace Blocks

/-- Equality or one full-grid face adjacency.  This is the exact combinatorial
content of the visual phrase "the same block or non-diagonal fuzz." -/
def WithinOneFace {d : ℕ}
    (p q : Geometry.Position d) : Prop :=
  p = q ∨ Geometry.Adjacent p q

namespace WithinOneFace

@[simp]
theorem refl {d : ℕ} (p : Geometry.Position d) : WithinOneFace p p :=
  Or.inl rfl

theorem symm {d : ℕ} {p q : Geometry.Position d}
    (h : WithinOneFace p q) : WithinOneFace q p := by
  rcases h with rfl | hadj
  · exact refl p
  · exact Or.inr hadj.symm

theorem translate {d : ℕ} (v : Geometry.Position d)
    {p q : Geometry.Position d} (h : WithinOneFace p q) :
    WithinOneFace (Geometry.Position.translate v p)
      (Geometry.Position.translate v q) := by
  rcases h with rfl | hadj
  · exact refl _
  · exact Or.inr (hadj.translate v)

theorem translate_iff {d : ℕ} (v p q : Geometry.Position d) :
    WithinOneFace (Geometry.Position.translate v p)
        (Geometry.Position.translate v q) ↔ WithinOneFace p q := by
  constructor
  · intro h
    have hback := h.translate (-v)
    simpa using hback
  · exact translate v

/-- The drawing-free L1 characterization: within-one-face means distance
zero or one. -/
theorem manhattanDist_le_one {d : ℕ} {p q : Geometry.Position d}
    (h : WithinOneFace p q) : Geometry.manhattanDist p q ≤ 1 := by
  rcases h with rfl | hadj
  · simp [Geometry.manhattanDist]
  · rw [hadj.manhattanDist_eq_one]

/-- **Within-one-face is not transitive**, and that is why a confinement
invariant cannot close its own fresh-block induction.

The configuration is the straight one: in the macroblock grid, a represented
block at `0`, one block of legal fuzz at `1`, and a further block at `2`.  Each
step is a single face; the composition is two, and clean mapping forbids it.

The induction that would like to close reads: the attaching cell has an occupied
neighbour, confinement puts that neighbour's block within one face of a
represented block, and the neighbour's block is face-adjacent to the fresh one —
so the fresh block is within *two*.  Nothing collapses that to one, and the
missing face is exactly what the construction's own discipline has to buy back:
a block that has not committed must not be able to sponsor a further fresh
block.  That is a statement about the construction, not about the geometry. -/
theorem not_forall_trans :
    ¬ ∀ (p q r : Geometry.Position 1),
        WithinOneFace p q → WithinOneFace q r → WithinOneFace p r := by
  intro h
  have h01 : WithinOneFace (d := 1) (fun _ => (0 : ℤ)) (fun _ => (1 : ℤ)) := by
    refine Or.inr ⟨⟨0, .positive⟩, ?_⟩
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp [Geometry.Position.translate, Geometry.Direction.step,
      Geometry.AxisSign.coefficient]
  have h12 : WithinOneFace (d := 1) (fun _ => (1 : ℤ)) (fun _ => (2 : ℤ)) := by
    refine Or.inr ⟨⟨0, .positive⟩, ?_⟩
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp [Geometry.Position.translate, Geometry.Direction.step,
      Geometry.AxisSign.coefficient]
  have h02 := h _ _ _ h01 h12
  have hd := WithinOneFace.manhattanDist_le_one h02
  rw [Geometry.manhattanDist] at hd
  simp at hd

end WithinOneFace

/-- The finite same-or-face-neighbor macroblock neighborhood of one center. -/
def faceNeighborhood {d : ℕ} (q : Geometry.Position d) :
    Finset (Geometry.Position d) :=
  insert q (Finset.univ.image fun direction : Geometry.Direction d =>
    Geometry.Position.translate direction.step q)

/-- Membership in the executable neighborhood has exactly the abstract
same-or-face-adjacent meaning. -/
theorem mem_faceNeighborhood_iff {d : ℕ}
    (p q : Geometry.Position d) :
    p ∈ faceNeighborhood q ↔ WithinOneFace p q := by
  constructor
  · intro hp
    rcases Finset.mem_insert.mp hp with heq | hp
    · exact Or.inl heq
    · rcases Finset.mem_image.mp hp with ⟨direction, _, hdirection⟩
      apply Or.inr
      simpa [hdirection] using (Geometry.Adjacent.of_step q direction).symm
  · rintro (rfl | hadj)
    · exact Finset.mem_insert_self _ _
    · rcases hadj.symm with ⟨direction, hdirection⟩
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr
        ⟨direction, Finset.mem_univ _, hdirection.symm⟩

/-- Finite union of face neighborhoods around a finite target support. -/
def nearBlocks {simulatorDim targetDim : ℕ}
    (slice : SliceEmbedding targetDim simulatorDim)
    (targetCells : Finset (Geometry.Position targetDim)) :
    Finset (Geometry.Position simulatorDim) :=
  targetCells.biUnion fun q => faceNeighborhood (slice.embed q)

theorem mem_nearBlocks_iff {simulatorDim targetDim : ℕ}
    (slice : SliceEmbedding targetDim simulatorDim)
    (targetCells : Finset (Geometry.Position targetDim))
    (p : Geometry.Position simulatorDim) :
    p ∈ nearBlocks slice targetCells ↔
      ∃ q ∈ targetCells, WithinOneFace p (slice.embed q) := by
  simp only [nearBlocks, Finset.mem_biUnion]
  constructor
  · rintro ⟨q, hq, hp⟩
    exact ⟨q, hq, (mem_faceNeighborhood_iff p (slice.embed q)).mp hp⟩
  · rintro ⟨q, hq, hp⟩
    exact ⟨q, hq, (mem_faceNeighborhood_iff p (slice.embed q)).mpr hp⟩

/-- Physical cells belonging to any macroblock in a finite index set. -/
def physicalCells {d : ℕ} (scale : ℕ+)
    (macroblocks : Finset (Geometry.Position d)) :
    Finset (Geometry.Position d) :=
  macroblocks.biUnion (cells scale)

theorem mem_physicalCells_iff {d : ℕ} (scale : ℕ+)
    (macroblocks : Finset (Geometry.Position d))
    (cell : Geometry.Position d) :
    cell ∈ physicalCells scale macroblocks ↔
      ∃ q ∈ macroblocks, cell ∈ cells scale q := by
  simp [physicalCells]

/-- A simulator macroblock is occupied when its extracted finite content is
nonempty. -/
def OccupiedBlock {simulatorDim : ℕ} {simulatorTile : Type*}
    (scale : ℕ+)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    (p : Geometry.Position simulatorDim) : Prop :=
  (extract scale simulator p).support.Nonempty

/-- Physical and macroblock formulations of block occupancy agree. -/
theorem occupiedBlock_iff_exists_physical
    {simulatorDim : ℕ} {scale : ℕ+} {simulatorTile : Type*}
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    (p : Geometry.Position simulatorDim) :
    OccupiedBlock scale simulator p ↔
      ∃ cell, cell ∈ cells scale p ∧ cell ∈ simulator.support :=
  extract_support_nonempty_iff scale simulator p

/-- **Nothing occupied shares a block with a fresh one.**  The direct form the
launch argument uses: if the block of `fresh` has no content, then no occupied
cell has that block index. -/
theorem blockIndex_ne_of_not_occupiedBlock {simulatorDim : ℕ}
    {simulatorTile : Type*} (scale : ℕ+)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    {fresh q : Geometry.Position simulatorDim}
    (hfresh : ¬ OccupiedBlock scale simulator (blockIndex scale fresh))
    {u : simulatorTile} (hq : simulator q = some u) :
    blockIndex scale q ≠ blockIndex scale fresh := by
  intro hc
  refine hfresh ((occupiedBlock_iff_exists_physical simulator _).mpr ⟨q, ?_, ?_⟩)
  · exact (mem_cells_iff scale _ q).mpr hc
  · simp [Configuration.support, hq]

/-- **The supporting block is face-adjacent to the fresh one, never equal to
it.**  Equality is excluded by freshness — an occupied neighbour inside the
fresh block would witness content in it — and `blockIndex` moves by at most one
face across one lattice step, so what is left is adjacency.

This is the step that costs the clean-mapping induction its off-by-one: the
supporting occurrence is in a *different* block from the one being started, so
confinement of the pre-state places the support within one face of a represented
block and the new block within two. -/
theorem blockIndex_adjacent_of_occupied_neighbour_of_fresh {simulatorDim : ℕ}
    {simulatorTile : Type*} (scale : ℕ+)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    {fresh : Geometry.Position simulatorDim}
    (e : Geometry.Direction simulatorDim)
    (hfresh : ¬ OccupiedBlock scale simulator (blockIndex scale fresh))
    {u : simulatorTile}
    (hq : simulator (Geometry.Position.translate e.step fresh) = some u) :
    Geometry.Adjacent (blockIndex scale (Geometry.Position.translate e.step fresh))
      (blockIndex scale fresh) := by
  rcases blockIndex_eq_or_adjacent_of_adjacent scale
    (⟨e, rfl⟩ : Geometry.Adjacent fresh (Geometry.Position.translate e.step fresh)) with
    heq | hadj
  · exact absurd heq.symm (blockIndex_ne_of_not_occupiedBlock scale simulator hfresh hq)
  · exact hadj.symm

/-- **The far end of a bond into a fresh macroblock is on the perimeter of its
own macroblock**, at the residue facing the fresh one.

This is the whole geometric content of "a publisher is a perimeter cell", and it
costs nothing: no atlas, no gadget layout, no property of the construction —
only that the destination block is empty while the source cell is occupied, plus
Euclidean division.  What it does *not* supply is the distinction between an
outward publisher and an inward receiver, which are both perimeter sites. -/
theorem offsetInt_of_occupied_neighbour_of_fresh {simulatorDim : ℕ}
    {simulatorTile : Type*} (scale : ℕ+)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    {fresh : Geometry.Position simulatorDim}
    (e : Geometry.Direction simulatorDim)
    (hfresh : ¬ OccupiedBlock scale simulator (blockIndex scale fresh))
    {u : simulatorTile}
    (hq : simulator (Geometry.Position.translate e.step fresh) = some u) :
    offsetInt scale (Geometry.Position.translate e.step fresh) e.axis =
      match e.sign with
      | Geometry.AxisSign.positive => 0
      | Geometry.AxisSign.negative => scaleInt scale - 1 := by
  have hback : Geometry.Position.translate e.opposite.step
      (Geometry.Position.translate e.step fresh) = fresh := by
    funext i
    simp [Geometry.Position.translate_apply, Geometry.Direction.step_opposite]
  have hne := blockIndex_ne_of_not_occupiedBlock scale simulator hfresh hq
  have hne' : blockIndex scale (Geometry.Position.translate e.opposite.step
      (Geometry.Position.translate e.step fresh))
      ≠ blockIndex scale (Geometry.Position.translate e.step fresh) := by
    rw [hback]
    exact fun hc => hne hc.symm
  have h := offsetInt_eq_of_blockIndex_translate_ne scale
    (Geometry.Position.translate e.step fresh) e.opposite hne'
  rw [Geometry.Direction.opposite_axis] at h
  rw [h]
  show (match e.sign.opposite with
      | Geometry.AxisSign.positive => scaleInt scale - 1
      | Geometry.AxisSign.negative => 0) = _
  cases e.sign <;> rfl


/-! ## Finite-support coordinate bounds

A finite seed may be drawn near the origin, but the negative proof needs the
coordinate-free fact hidden by that picture: in every chosen macroblock axis,
its occupied blocks have a finite upper bound.  These lemmas apply to any
finite physical configuration and therefore do not depend on the aTAM tile
model or on the two-dimensional witness.
-/

/-- Finite physical support has a uniform upper bound on each macroblock
coordinate.  The bound is obtained from the finite image of the support under
the Euclidean block-address map. -/
theorem exists_blockIndex_axis_upperBound
    {simulatorDim : ℕ} {simulatorTile : Type*}
    {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}
    (hsupport : simulator.support.Finite) (scale : ℕ+)
    (axis : Fin simulatorDim) :
    ∃ bound : ℤ, ∀ cell ∈ simulator.support,
      blockIndex scale cell axis ≤ bound := by
  let coordinates : Set ℤ :=
    (fun cell => blockIndex scale cell axis) '' simulator.support
  have hfinite : coordinates.Finite := hsupport.image _
  rcases hfinite.exists_le with ⟨bound, hbound⟩
  refine ⟨bound, ?_⟩
  intro cell hcell
  exact hbound _ ⟨cell, hcell, rfl⟩

/-- No block strictly beyond a support bound can be occupied.  This is the
semantic replacement for choosing a diagram far enough east of a fixed finite
seed. -/
theorem not_occupiedBlock_of_axis_gt_upperBound
    {simulatorDim : ℕ} {simulatorTile : Type*}
    {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}
    {scale : ℕ+} {axis : Fin simulatorDim} {bound : ℤ}
    (hbound : ∀ cell ∈ simulator.support,
      blockIndex scale cell axis ≤ bound)
    {block : Geometry.Position simulatorDim} (hfar : bound < block axis) :
    ¬OccupiedBlock scale simulator block := by
  intro hoccupied
  rcases (occupiedBlock_iff_exists_physical simulator block).mp hoccupied with
    ⟨cell, hcellBlock, hcellSupport⟩
  have hindex : blockIndex scale cell = block :=
    (mem_cells_iff scale block cell).mp hcellBlock
  have hle := hbound cell hcellSupport
  rw [hindex] at hle
  omega

/-- Configuration extension can only add occupied macroblocks. -/
theorem OccupiedBlock.mono
    {simulatorDim : ℕ} {scale : ℕ+} {simulatorTile : Type*}
    {small large : Configuration (Geometry.Position simulatorDim) simulatorTile}
    (hsub : Configuration.IsSubconfiguration small large)
    {p : Geometry.Position simulatorDim}
    (hoccupied : OccupiedBlock scale small p) :
    OccupiedBlock scale large p := by
  rcases hoccupied with ⟨offset, hoffset⟩
  exact ⟨offset, (extract_mono scale hsub p).support_mono hoffset⟩

/-- An unoccupied macroblock has the literal empty finite content. -/
theorem extract_eq_empty_of_not_occupiedBlock
    {simulatorDim : ℕ} {scale : ℕ+} {simulatorTile : Type*}
    {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}
    {p : Geometry.Position simulatorDim}
    (hempty : ¬OccupiedBlock scale simulator p) :
    extract scale simulator p = Configuration.empty := by
  funext offset
  cases hvalue : extract scale simulator p offset with
  | none => rfl
  | some value =>
      have hoffset : offset ∈ (extract scale simulator p).support := by
        change extract scale simulator p offset ≠ none
        rw [hvalue]
        simp
      exact (hempty ⟨offset, hoffset⟩).elim

/-- Finite physical and represented support force the decoder to leave the
empty block undefined.  Otherwise every empty canonical block would decode to
the same tile, producing infinitely many represented cells. -/
theorem Representation.emptyUndefined_of_finite_supports
    {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    [Infinite (Geometry.Position targetDim)]
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    (hsimulator : simulator.support.Finite)
    (hrepresented : (R.represented slice simulator).support.Finite) :
    R.EmptyUndefined := by
  classical
  let sampledOccupied : Set (Geometry.Position targetDim) :=
    (fun cell => slice.project (blockIndex scale cell)) '' simulator.support
  have hsampled : sampledOccupied.Finite := hsimulator.image _
  have hbad :
      ((R.represented slice simulator).support ∪ sampledOccupied).Finite :=
    hrepresented.union hsampled
  rcases hbad.exists_notMem with ⟨q, hq⟩
  have hqRepresented : q ∉ (R.represented slice simulator).support := by
    intro hmem
    exact hq (Or.inl hmem)
  have hqSampled : q ∉ sampledOccupied := by
    intro hmem
    exact hq (Or.inr hmem)
  have hqEmpty : ¬OccupiedBlock scale simulator (slice.embed q) := by
    intro hoccupied
    rcases (occupiedBlock_iff_exists_physical simulator
      (slice.embed q)).mp hoccupied with ⟨cell, hcellBlock, hcellSupport⟩
    apply hqSampled
    refine ⟨cell, hcellSupport, ?_⟩
    have hindex := (mem_cells_iff scale (slice.embed q) cell).mp hcellBlock
    change slice.project (blockIndex scale cell) = q
    rw [hindex, slice.project_embed_apply]
  have hextract :
      extract scale simulator (slice.embed q) = Configuration.empty :=
    extract_eq_empty_of_not_occupiedBlock hqEmpty
  have hdecode : R.represented slice simulator q = none := by
    cases hvalue : R.represented slice simulator q with
    | none => rfl
    | some target =>
        apply False.elim
        apply hqRepresented
        change R.represented slice simulator q ≠ none
        rw [hvalue]
        simp
  change R.decode (extract scale simulator (slice.embed q)) = none at hdecode
  rw [hextract] at hdecode
  exact hdecode

/-- With an empty-undefined decoder, every represented target tile is backed
by an actually occupied canonical simulator macroblock. -/
theorem Representation.occupiedBlock_of_mem_represented_support
    {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    (hempty : R.EmptyUndefined) {q : Geometry.Position targetDim}
    (hq : q ∈ (R.represented slice simulator).support) :
    OccupiedBlock scale simulator (slice.embed q) := by
  by_contra hnot
  have hextract :
      extract scale simulator (slice.embed q) = Configuration.empty :=
    extract_eq_empty_of_not_occupiedBlock hnot
  rcases (R.mem_represented_support_iff slice simulator q).mp hq with
    ⟨target, hdecode⟩
  rw [hextract, hempty] at hdecode
  contradiction

/-- A finite physical assembly has a finite decoded image once empty blocks
are required to decode as empty.  This is the precise replacement for the
visual assumption that only drawn macroblocks can carry represented tiles:
every represented coordinate is charged to an occupied physical cell in its
canonical macroblock. -/
theorem Representation.finite_represented_support_of_finite_support
    {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    (hempty : R.EmptyUndefined) (hsimulator : simulator.support.Finite) :
    (R.represented slice simulator).support.Finite := by
  classical
  apply (hsimulator.image
    (fun cell => slice.project (blockIndex scale cell))).subset
  intro q hq
  have hoccupied := R.occupiedBlock_of_mem_represented_support
    slice simulator hempty hq
  rcases (occupiedBlock_iff_exists_physical simulator
      (slice.embed q)).mp hoccupied with
    ⟨cell, hcellBlock, hcellSupport⟩
  refine ⟨cell, hcellSupport, ?_⟩
  have hindex : blockIndex scale cell = slice.embed q :=
    (mem_cells_iff scale (slice.embed q) cell).mp hcellBlock
  change slice.project (blockIndex scale cell) = q
  rw [hindex, slice.project_embed_apply]

/-- If placing one physical tile makes a previously empty macroblock
occupied, the fresh cell belongs to exactly that macroblock. -/
theorem OccupiedBlock.blockIndex_of_place_of_not_occupied
    {d : ℕ} {scale : ℕ+} {simulatorTile : Type*}
    {assembly : Configuration (Geometry.Position d) simulatorTile}
    {cell : Geometry.Position d} {tile : simulatorTile}
    {block : Geometry.Position d}
    (hafter : OccupiedBlock scale (assembly.place cell tile) block)
    (hbefore : ¬OccupiedBlock scale assembly block) :
    blockIndex scale cell = block := by
  rcases (occupiedBlock_iff_exists_physical
    (assembly.place cell tile) block).mp hafter with
    ⟨witness, hwitnessBlock, hwitnessOccupied⟩
  by_cases hwitness : witness = cell
  · subst witness
    exact (mem_cells_iff scale block cell).mp hwitnessBlock
  · have hold : witness ∈ assembly.support := by
      change assembly witness ≠ none
      rw [← Configuration.place_of_ne assembly tile hwitness]
      exact hwitnessOccupied
    apply False.elim
    apply hbefore
    exact (occupiedBlock_iff_exists_physical assembly block).mpr
      ⟨witness, hwitnessBlock, hold⟩

/-- If the macroblock containing a physical cell is empty, that particular
cell is vacant.  This is the direct bridge from a geometric empty-block
certificate to a one-tile replay freshness obligation. -/
theorem vacant_of_not_occupiedBlock
    {d : ℕ} {scale : ℕ+} {simulatorTile : Type*}
    {assembly : Configuration (Geometry.Position d) simulatorTile}
    {cell : Geometry.Position d}
    (hempty : ¬OccupiedBlock scale assembly (blockIndex scale cell)) :
    Configuration.Vacant assembly cell := by
  cases hcell : assembly cell with
  | none => exact hcell
  | some tile =>
      exact (hempty ((occupiedBlock_iff_exists_physical assembly
        (blockIndex scale cell)).mpr
        ⟨cell, (mem_cells_iff scale (blockIndex scale cell) cell).mpr rfl,
          by simp [Configuration.support, hcell]⟩)).elim

/-- A macroblock is occupied in an immutable omega union exactly when it is
already occupied at some finite stage. -/
theorem occupiedBlock_limit_iff
    {simulatorDim : ℕ} {scale : ℕ+} {simulatorTile : Type*}
    (chain : Configuration.OmegaChain
      (Geometry.Position simulatorDim) simulatorTile)
    (p : Geometry.Position simulatorDim) :
    OccupiedBlock scale chain.limit p ↔
      ∃ n, OccupiedBlock scale (chain.state n) p := by
  constructor
  · rintro ⟨offset, hoffset⟩
    change chain.limit (cellOf scale p offset) ≠ none at hoffset
    cases hlimit : chain.limit (cellOf scale p offset) with
    | none => exact (hoffset hlimit).elim
    | some tile =>
        rcases (chain.limit_eq_some_iff (cellOf scale p offset) tile).mp
            hlimit with ⟨n, hn⟩
        refine ⟨n, offset, ?_⟩
        change chain.state n (cellOf scale p offset) ≠ none
        simp [hn]
  · rintro ⟨n, hn⟩
    exact hn.mono (chain.stage_le_limit n)

/-- The exceptional clean case printed on page 11: all occupied macroblocks,
if any, lie in the literal origin block. -/
def OriginPinned {simulatorDim : ℕ}
    {simulatorTile : Type*}
    (scale : ℕ+)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile) :
    Prop :=
  ∀ p, OccupiedBlock scale simulator p → p = Geometry.Position.origin

/-- A simulator block is supported by the represented target image when it
is the canonical block of a represented target cell or one simulator face
away from that canonical block. -/
def NearRepresented
    {simulatorDim targetDim : ℕ} {targetTile : Type*}
    (slice : SliceEmbedding targetDim simulatorDim)
    (target : Configuration (Geometry.Position targetDim) targetTile)
    (p : Geometry.Position simulatorDim) : Prop :=
  ∃ q, q ∈ target.support ∧ WithinOneFace p (slice.embed q)

/-- The repaired clean-mapping predicate.  All distance is measured before
projection, in the simulator macrogrid. -/
def MapsCleanlyTo
    {simulatorDim targetDim : ℕ}
    {simulatorTile targetTile : Type*}
    (scale : ℕ+)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    (target : Configuration (Geometry.Position targetDim) targetTile) : Prop :=
  OriginPinned scale simulator ∨
    ∀ p, OccupiedBlock scale simulator p → NearRepresented slice target p

/-- Clean mapping under a local representation uses its induced raw target
configuration. -/
def Representation.MapsCleanly
    {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile) :
    Prop :=
  MapsCleanlyTo scale slice simulator (R.represented slice simulator)

/-- A non-origin occupied macroblock in a clean assembly has an explicit
represented target witness at full-grid face distance at most one.  This is
the positive elimination rule behind the phrase “the block must be fuzz next
to a represented tile”; the exceptional origin-only clause is discharged
explicitly rather than silently ignored. -/
theorem MapsCleanlyTo.nearRepresented_of_occupiedBlock
    {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    {slice : SliceEmbedding targetDim simulatorDim}
    {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}
    {target : Configuration (Geometry.Position targetDim) targetTile}
    (hclean : MapsCleanlyTo scale slice simulator target)
    {p : Geometry.Position simulatorDim}
    (hnonorigin : p ≠ Geometry.Position.origin)
    (hoccupied : OccupiedBlock scale simulator p) :
    NearRepresented slice target p := by
  rcases hclean with horigin | hregular
  · exact (hnonorigin (horigin p hoccupied)).elim
  · exact hregular p hoccupied

/-- Drawing-free elimination rule for clean fuzz.  A non-origin macroblock
that is not the same as, or face-adjacent to, any represented target cell
cannot contain a simulator tile.  This is the logical content behind every
"the shaded block must be empty" step in the later geometric proof. -/
theorem MapsCleanlyTo.not_occupiedBlock_of_not_nearRepresented
    {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    {slice : SliceEmbedding targetDim simulatorDim}
    {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}
    {target : Configuration (Geometry.Position targetDim) targetTile}
    (hclean : MapsCleanlyTo scale slice simulator target)
    {p : Geometry.Position simulatorDim}
    (hnonorigin : p ≠ Geometry.Position.origin)
    (hfar : ¬NearRepresented slice target p) :
    ¬OccupiedBlock scale simulator p := by
  intro hoccupied
  rcases hclean with horigin | hregular
  · exact hnonorigin (horigin p hoccupied)
  · exact hfar (hregular p hoccupied)

/-- Pointwise target-support form of the clean-fuzz eliminator. -/
theorem MapsCleanlyTo.not_occupiedBlock_of_forall_not_withinOneFace
    {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    {slice : SliceEmbedding targetDim simulatorDim}
    {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}
    {target : Configuration (Geometry.Position targetDim) targetTile}
    (hclean : MapsCleanlyTo scale slice simulator target)
    {p : Geometry.Position simulatorDim}
    (hnonorigin : p ≠ Geometry.Position.origin)
    (hfar : ∀ q, q ∈ target.support →
      ¬WithinOneFace p (slice.embed q)) :
    ¬OccupiedBlock scale simulator p := by
  apply hclean.not_occupiedBlock_of_not_nearRepresented hnonorigin
  rintro ⟨q, hq, hnear⟩
  exact hfar q hq hnear

/-- Clean mapping is closed under immutable omega unions when each finite
stage is clean relative to its own represented image.  A non-origin block
born at one finite stage rules out the exceptional origin-only branch at all
later common stages; the regular represented witness then persists to the
limit. -/
theorem Representation.mapsCleanly_limit
    {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (chain : Configuration.OmegaChain
      (Geometry.Position simulatorDim) simulatorTile)
    (hclean : ∀ n, R.MapsCleanly slice (chain.state n)) :
    R.MapsCleanly slice chain.limit := by
  classical
  by_cases horigin : OriginPinned scale chain.limit
  · exact Or.inl horigin
  · apply Or.inr
    have hnonorigin : ∃ r,
        OccupiedBlock scale chain.limit r ∧
          r ≠ Geometry.Position.origin := by
      by_contra hnone
      apply horigin
      intro r hr
      by_contra hrne
      exact hnone ⟨r, hr, hrne⟩
    rcases hnonorigin with ⟨r, hr, hrne⟩
    rcases (occupiedBlock_limit_iff chain r).mp hr with ⟨nr, hrNr⟩
    intro p hp
    rcases (occupiedBlock_limit_iff chain p).mp hp with ⟨np, hpNp⟩
    let k := max nr np
    have hrK : OccupiedBlock scale (chain.state k) r :=
      hrNr.mono (chain.mono (Nat.le_max_left nr np))
    have hpK : OccupiedBlock scale (chain.state k) p :=
      hpNp.mono (chain.mono (Nat.le_max_right nr np))
    rcases hclean k with hkOrigin | hkRegular
    · exact (hrne (hkOrigin r hrK)).elim
    · rcases hkRegular p hpK with ⟨q, hq, hface⟩
      refine ⟨q, ?_, hface⟩
      exact (R.represented_mono slice (chain.stage_le_limit k)).support_mono hq

/-- The exceptional origin-pinned branch is sufficient independently of the
represented image. -/
theorem mapsCleanlyTo_of_originPinned
    {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    {slice : SliceEmbedding targetDim simulatorDim}
    {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}
    {target : Configuration (Geometry.Position targetDim) targetTile}
    (horigin : OriginPinned scale simulator) :
    MapsCleanlyTo scale slice simulator target :=
  Or.inl horigin

/-- Enlarging only the represented target support preserves every existing
near-represented witness. -/
theorem NearRepresented.mono
    {simulatorDim targetDim : ℕ} {targetTile : Type*}
    {slice : SliceEmbedding targetDim simulatorDim}
    {small large : Configuration (Geometry.Position targetDim) targetTile}
    (hsub : Configuration.IsSubconfiguration small large)
    {p : Geometry.Position simulatorDim}
    (hnear : NearRepresented slice small p) :
    NearRepresented slice large p := by
  rcases hnear with ⟨q, hq, hface⟩
  exact ⟨q, hsub.support_mono hq, hface⟩

/-- Clean mapping to a finite represented support forces the entire simulator
configuration to be finite.  The proof first bounds occupied macroblocks by a
finite full-grid face neighborhood and then expands each finite macroblock.
This is the drawing-free finiteness argument used when an omega production has
a finite decoded image. -/
theorem finite_support_of_mapsCleanlyTo
    {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    {slice : SliceEmbedding targetDim simulatorDim}
    {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}
    {target : Configuration (Geometry.Position targetDim) targetTile}
    (hclean : MapsCleanlyTo scale slice simulator target)
    (htarget : target.support.Finite) : simulator.support.Finite := by
  classical
  rcases hclean with horigin | hregular
  · apply (cells scale (Geometry.Position.origin :
        Geometry.Position simulatorDim)).finite_toSet.subset
    intro cell hcell
    have hoccupied :
        OccupiedBlock scale simulator (blockIndex scale cell) :=
      (occupiedBlock_iff_exists_physical simulator
        (blockIndex scale cell)).mpr
        ⟨cell, (mem_cells_iff scale (blockIndex scale cell) cell).mpr rfl,
          hcell⟩
    have hindex := horigin (blockIndex scale cell) hoccupied
    exact (mem_cells_iff scale Geometry.Position.origin cell).mpr hindex
  · let targetCells : Finset (Geometry.Position targetDim) := htarget.toFinset
    let macroblocks : Finset (Geometry.Position simulatorDim) :=
      nearBlocks slice targetCells
    let region : Finset (Geometry.Position simulatorDim) :=
      physicalCells scale macroblocks
    apply region.finite_toSet.subset
    intro cell hcell
    have hoccupied :
        OccupiedBlock scale simulator (blockIndex scale cell) :=
      (occupiedBlock_iff_exists_physical simulator
        (blockIndex scale cell)).mpr
        ⟨cell, (mem_cells_iff scale (blockIndex scale cell) cell).mpr rfl,
          hcell⟩
    rcases hregular (blockIndex scale cell) hoccupied with
      ⟨q, hq, hface⟩
    have hqFinite : q ∈ targetCells := by
      simpa [targetCells] using hq
    have hblock : blockIndex scale cell ∈ macroblocks := by
      exact (mem_nearBlocks_iff slice targetCells _).mpr
        ⟨q, hqFinite, hface⟩
    exact (mem_physicalCells_iff scale macroblocks cell).mpr
      ⟨blockIndex scale cell, hblock,
        (mem_cells_iff scale (blockIndex scale cell) cell).mpr rfl⟩

/-- Off the canonical 2D target slice, a block within one simulator face has
the same horizontal coordinates and height exactly `-1` or `1`.  This theorem
is the formal content behind the permitted vertical-fuzz cases in drawings. -/
theorem plane2In3_withinOneFace_offSlice
    (p : Geometry.Position 3) (q : Geometry.Position 2)
    (hnear : WithinOneFace p (SliceEmbedding.plane2In3.embed q))
    (hoff : ¬SliceEmbedding.plane2In3.OnSlice p) :
    p 0 = q 0 ∧ p 1 = q 1 ∧ (p 2 = -1 ∨ p 2 = 1) := by
  have hheight : p 2 ≠ 0 := by
    intro hz
    exact hoff ((SliceEmbedding.plane2In3_onSlice_iff p).mpr hz)
  rcases hnear with heq | hadj
  · subst p
    simp at hheight
  · rcases hadj.symm with ⟨direction, hp⟩
    rcases direction with ⟨axis, sign⟩
    have hp0 := congrFun hp 0
    have hp1 := congrFun hp 1
    have hp2 := congrFun hp 2
    fin_cases axis <;> cases sign <;>
      simp [SliceEmbedding.plane2In3, Geometry.Position.translate,
        Geometry.Direction.step, Geometry.AxisSign.coefficient]
        at hp0 hp1 hp2 ⊢ <;>
      omega

/-- Hence vertical plus horizontal displacement is diagonal fuzz and cannot
be justified by one face adjacency. -/
theorem plane2In3_not_withinOneFace_of_offSlice_horizontal_mismatch
    (p : Geometry.Position 3) (q : Geometry.Position 2)
    (hoff : ¬SliceEmbedding.plane2In3.OnSlice p)
    (hhorizontal : p 0 ≠ q 0 ∨ p 1 ≠ q 1) :
    ¬WithinOneFace p (SliceEmbedding.plane2In3.embed q) := by
  intro hnear
  obtain ⟨hx, hy, _⟩ := plane2In3_withinOneFace_offSlice p q hnear hoff
  exact hhorizontal.elim (fun h => h hx) (fun h => h hy)

/-- Remote off-plane blocks are rejected even when projection lands on a
represented target coordinate. -/
theorem plane2In3_not_withinOneFace_of_remote_height
    (p : Geometry.Position 3) (q : Geometry.Position 2)
    (hremote : p 2 ≠ -1 ∧ p 2 ≠ 0 ∧ p 2 ≠ 1) :
    ¬WithinOneFace p (SliceEmbedding.plane2In3.embed q) := by
  intro hnear
  have hoff : ¬SliceEmbedding.plane2In3.OnSlice p := by
    rw [SliceEmbedding.plane2In3_onSlice_iff]
    exact hremote.2.1
  obtain ⟨_, _, hheight⟩ :=
    plane2In3_withinOneFace_offSlice p q hnear hoff
  exact hheight.elim hremote.1 hremote.2.2

end Blocks
end Tile


