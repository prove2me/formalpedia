-- Prove2me | Definitions.hex_c9.hex_3e.Def_Tile_Simulation_CleanConfinement_r3
-- name    : Tile_Simulation_CleanConfinement_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-15T18:51:38.291418+00:00
-- url     : https://prove2.me/theorems/c93ed0b0-4b0e-49d0-9b40-df97ef98e20b
-- title:
--   Tile.Simulation.CleanConfinement
-- statement:
--   Module `Tile.Simulation.CleanConfinement` of the tile formalization, verbatim at repository commit `93b58c9d`, with project imports pointing at the sibling definition bundles and diagnostic commands removed. Republished under a new name because platform definitions are immutable and this module's text, or the text of something it imports, changed with the seed-interface repair (ERRATA F5: the seedBond field is deleted; the seed is indexed by its own boundary pattern).
-- source:
--   https://github.com/xiangyazi24/tile/blob/93b58c9d3cf643f7be65e6ca45b598d258fd5ec5/Tile/Simulation/CleanConfinement.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Definitions.hex_ad.hex_ef.Def_Tile_Simulation_Productions_r3
import Definitions.hex_e7.hex_c4.Def_Tile_Blocks_CommitFamily_r3
import Definitions.hex_be.hex_ec.Def_Tile_ATAM_InventoryExtension_r3

/-!
# Support confinement: the reusable core of clean mapping

Gate D2 of the Section 4 checklist asks for one clause of Definition 2.1:

```
clean : ∀ source : simulator.State, simulator.Producible source →
  R.MapsCleanly slice source.1
```

This file builds the *system-independent* half of that obligation.  Nothing
here mentions `Follows`, a schedule, a generation counter, or any concrete
K5/K6/K7 platform, so every declaration survives the C7/C8 propagation
extension unchanged.

## The invariant

`Blocks.Representation.SupportConfined` is the origin-exception-free
strengthening of `Blocks.Representation.MapsCleanly`: every occupied simulator
macroblock is the canonical block of a represented target cell, or one
full-grid face away from one.  The measurement happens in the simulator
macrogrid, exactly as in `Blocks.MapsCleanlyTo`.

Two properties make this the right induction carrier, and both are proved
below.

* It is **self-indexed**.  The right-hand side is the state's *own* represented
  image, so adding generations of committed owners enlarges both sides at
  once and never rewrites the statement.  This is why the D2 statement can be
  fixed before C9 lands.
* It is **monotone**, whereas `MapsCleanlyTo` is not.  The page-11 origin
  exception is a global disjunct: a state that is clean only because it is
  origin-pinned gives no witness for the origin block itself, so the exception
  cannot be carried across the step that first occupies a non-origin block.
  `Representation.supportConfined_of_originPinned` repairs this once and for
  all: an origin-pinned state is *confined* as soon as its origin block
  decodes, which is exactly what a decoded-seed witness supplies.

## What is reduced to what

`Simulation.mapsCleanly_of_producible` closes the whole D2 clause for an
arbitrary aTAM system from exactly two inputs:

* `hseed`   — the seed is confined;
* `hfresh`  — `Simulation.FreshBlockBacked`, a *single* obligation at the one
  macroblock that a legal attachment can newly occupy.

Both the finite and the omega branches of `ATAM.System.Producible` are
discharged here.  `hfresh` is quantified over every legal state satisfying the
invariant and every `CanAttach` candidate, never over a scheduled run, so the
result holds under arbitrary interleaving by construction.

## Erasure transport

`Blocks.supportConfined_map_iff` transports confinement across any carrier
erasure or lift of the pointwise shape `fun cell => (a cell).map f` — which is
the literal definition of every erasure in the K6 carrier stack.  It needs no
production, stability, or bond hypothesis, because macroblock occupancy is a
support property and the map is occupancy-preserving in both directions.  Its
one real hypothesis is that the two block decoders agree on the slice; that is
the precise price of the fact that erasure only decreases bonds.
-/

set_option autoImplicit false

namespace Tile
namespace Blocks

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}

/-! ## 1. The invariant -/

/-- Every occupied simulator macroblock is backed by a represented target
cell at full-grid face distance at most one.

This is `Blocks.MapsCleanlyTo` with the page-11 origin disjunct removed.  It
is deliberately *not* called clean mapping: it is strictly stronger, and the
strengthening is what makes it survive one growth step. -/
def Representation.SupportConfined
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile) :
    Prop :=
  ∀ p, OccupiedBlock scale simulator p →
    NearRepresented slice (R.represented slice simulator) p

namespace Representation

variable {R : Representation simulatorDim targetDim scale simulatorTile targetTile}
  {slice : SliceEmbedding targetDim simulatorDim}
  {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}

/-- Confinement is the regular branch of clean mapping, hence implies it. -/
theorem SupportConfined.mapsCleanly (h : R.SupportConfined slice simulator) :
    R.MapsCleanly slice simulator :=
  Or.inr h

/-- Confinement read at one physical cell of the support. -/
theorem SupportConfined.nearRepresented_blockIndex
    (h : R.SupportConfined slice simulator)
    {cell : Geometry.Position simulatorDim} (hcell : cell ∈ simulator.support) :
    NearRepresented slice (R.represented slice simulator)
      (blockIndex scale cell) := by
  apply h
  exact (occupiedBlock_iff_exists_physical simulator (blockIndex scale cell)).mpr
    ⟨cell, (mem_cells_iff scale (blockIndex scale cell) cell).mpr rfl, hcell⟩

/-- Cell-level sufficient form: it is enough to back the canonical macroblock
of every occupied physical cell.  Concrete platform atlases produce facts about
physical cells, not about macroblocks, so this is the usual entry point. -/
theorem supportConfined_of_forall_mem_support
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    (hbacked : ∀ cell ∈ simulator.support,
      NearRepresented slice (R.represented slice simulator)
        (blockIndex scale cell)) :
    R.SupportConfined slice simulator := by
  intro p hp
  rcases (occupiedBlock_iff_exists_physical simulator p).mp hp with
    ⟨cell, hcell, hmem⟩
  have hindex : blockIndex scale cell = p :=
    (mem_cells_iff scale p cell).mp hcell
  rw [← hindex]
  exact hbacked cell hmem

end Representation

/-! ## 2. Backing a single macroblock -/

/-- A decoded canonical block backs every macroblock within one face of it.
This is the generic discharger for a fresh block that is fuzz beside a block
which already decodes. -/
theorem nearRepresented_of_withinOneFace_of_decode
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    {p : Geometry.Position simulatorDim} {q : Geometry.Position targetDim}
    {target : targetTile}
    (hdecode : R.decode (extract scale simulator (slice.embed q)) = some target)
    (hnear : WithinOneFace p (slice.embed q)) :
    NearRepresented slice (R.represented slice simulator) p :=
  ⟨q, (R.mem_represented_support_iff slice simulator q).mpr ⟨target, hdecode⟩,
    hnear⟩

/-- A macroblock that decodes backs itself.  This is the generic discharger
for a fresh block that carries its own commitment. -/
theorem nearRepresented_self_of_decode
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    {q : Geometry.Position targetDim} {target : targetTile}
    (hdecode : R.decode (extract scale simulator (slice.embed q)) = some target) :
    NearRepresented slice (R.represented slice simulator) (slice.embed q) :=
  nearRepresented_of_withinOneFace_of_decode R slice simulator hdecode
    (WithinOneFace.refl _)

/-- Backing survives any enlargement of the simulator configuration, because a
valid representation only enlarges its image. -/
theorem NearRepresented.mono_represented
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    {small large : Configuration (Geometry.Position simulatorDim) simulatorTile}
    (hsub : Configuration.IsSubconfiguration small large)
    {p : Geometry.Position simulatorDim}
    (hnear : NearRepresented slice (R.represented slice small) p) :
    NearRepresented slice (R.represented slice large) p :=
  NearRepresented.mono (R.represented_mono slice hsub) hnear

/-- A committed layout in the canonical block of `q` backs every macroblock
within one face of `slice.embed q`, under the induced family representation.
This is the active-family form of `nearRepresented_of_withinOneFace_of_decode`:
its hypothesis is exactly one seal plus its required code fragment. -/
theorem CommitFamily.nearRepresented_of_committedId
    {Layout : Type*} [Fintype Layout] [DecidableEq Layout]
    {SimulatorTile TargetTile : Type*} [DecidableEq SimulatorTile]
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    (targetDim : ℕ) (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) SimulatorTile)
    {p : Geometry.Position simulatorDim} {q : Geometry.Position targetDim}
    {layout : Layout} {id : Fin family.targetCount}
    (hcommitted :
      family.CommittedId (extract scale simulator (slice.embed q)) layout id)
    (hnear : WithinOneFace p (slice.embed q)) :
    NearRepresented slice
      ((family.toRepresentation targetDim).represented slice simulator) p :=
  nearRepresented_of_withinOneFace_of_decode (family.toRepresentation targetDim)
    slice simulator (family.decode_eq_some_of_committedId hcommitted) hnear

/-! ## 3. The origin exception, repaired -/

/-- Every slice embedding is additive, so it fixes the lattice origin. -/
@[simp]
theorem SliceEmbedding.embed_origin
    (slice : SliceEmbedding targetDim simulatorDim) :
    slice.embed (Geometry.Position.origin : Geometry.Position targetDim) =
      (Geometry.Position.origin : Geometry.Position simulatorDim) := by
  change slice.embed 0 = 0
  exact map_zero slice.embed

/-- The page-11 origin-pinned branch becomes genuine confinement as soon as
the origin macroblock decodes.

This is the load-bearing repair.  `Blocks.mapsCleanlyTo_of_originPinned`
produces clean mapping with no witness at all, and that witness-free form
cannot be pushed through the growth step that first occupies a non-origin
block.  A decoded-seed witness supplies exactly `horiginRepresented`. -/
theorem Representation.supportConfined_of_originPinned_of_nearRepresented
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}
    (horigin : OriginPinned scale simulator)
    (hnear : NearRepresented slice (R.represented slice simulator)
      (Geometry.Position.origin : Geometry.Position simulatorDim)) :
    R.SupportConfined slice simulator := by
  intro p hp
  have hpOrigin : p = Geometry.Position.origin := horigin p hp
  subst hpOrigin
  exact hnear

/-- The common instance: the origin target cell itself is represented. -/
theorem Representation.supportConfined_of_originPinned
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}
    (horigin : OriginPinned scale simulator)
    (horiginRepresented :
      (Geometry.Position.origin : Geometry.Position targetDim) ∈
        (R.represented slice simulator).support) :
    R.SupportConfined slice simulator := by
  refine R.supportConfined_of_originPinned_of_nearRepresented slice horigin ?_
  refine ⟨Geometry.Position.origin, horiginRepresented, ?_⟩
  rw [SliceEmbedding.embed_origin]
  exact WithinOneFace.refl _

/-! ## 4. Monotone growth -/

/-- Confinement extends to a larger configuration once the *freshly* occupied
macroblocks are backed.  Blocks that were already occupied keep their old
witness, upgraded along the enlarged represented image. -/
theorem Representation.supportConfined_of_isSubconfiguration
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    {small large : Configuration (Geometry.Position simulatorDim) simulatorTile}
    (hsub : Configuration.IsSubconfiguration small large)
    (hsmall : R.SupportConfined slice small)
    (hfresh : ∀ p, OccupiedBlock scale large p → ¬OccupiedBlock scale small p →
      NearRepresented slice (R.represented slice large) p) :
    R.SupportConfined slice large := by
  intro p hp
  by_cases hold : OccupiedBlock scale small p
  · exact NearRepresented.mono_represented R slice hsub (hsmall p hold)
  · exact hfresh p hp hold

/-- One physical placement can newly occupy at most the macroblock of its own
cell, so the growth obligation collapses to a single block.

This is the reduction that the whole gate rests on. -/
theorem Representation.supportConfined_place
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}
    {cell : Geometry.Position simulatorDim} {tile : simulatorTile}
    (hfree : Configuration.Vacant simulator cell)
    (hbefore : R.SupportConfined slice simulator)
    (hfresh : ¬OccupiedBlock scale simulator (blockIndex scale cell) →
      NearRepresented slice (R.represented slice (simulator.place cell tile))
        (blockIndex scale cell)) :
    R.SupportConfined slice (simulator.place cell tile) := by
  refine R.supportConfined_of_isSubconfiguration slice
    (Configuration.isSubconfiguration_place hfree) hbefore ?_
  intro p hp hold
  have hindex : blockIndex scale cell = p :=
    OccupiedBlock.blockIndex_of_place_of_not_occupied hp hold
  subst hindex
  exact hfresh hold

/-- Confinement passes to an immutable omega union with no origin case
analysis: a block occupied in the limit is occupied at a finite stage, and
that stage's witness persists into the limit image. -/
theorem Representation.supportConfined_limit
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (chain : Configuration.OmegaChain
      (Geometry.Position simulatorDim) simulatorTile)
    (hstage : ∀ n, R.SupportConfined slice (chain.state n)) :
    R.SupportConfined slice chain.limit := by
  intro p hp
  rcases (occupiedBlock_limit_iff chain p).mp hp with ⟨n, hn⟩
  exact NearRepresented.mono_represented R slice (chain.stage_le_limit n)
    (hstage n p hn)

/-! ## 5. Finiteness -/

/-- A confined simulator state with a finite decoded image is itself finite. -/
theorem Representation.finite_support_of_supportConfined
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}
    (hconfined : R.SupportConfined slice simulator)
    (hfinite : (R.represented slice simulator).support.Finite) :
    simulator.support.Finite :=
  finite_support_of_mapsCleanlyTo hconfined.mapsCleanly hfinite

/-! ## 6. Transport across a carrier erasure -/

section Erasure

variable {bigTile smallTile : Type*}

/-- A pointwise `Option.map` relation between two configurations is inherited
by every extracted macroblock content. -/
theorem extract_of_map
    (f : bigTile → smallTile)
    (big : Configuration (Geometry.Position simulatorDim) bigTile)
    (small : Configuration (Geometry.Position simulatorDim) smallTile)
    (hmap : ∀ cell, small cell = (big cell).map f)
    (p : Geometry.Position simulatorDim) (r : Offset simulatorDim scale) :
    extract scale small p r = (extract scale big p r).map f :=
  hmap (cellOf scale p r)

/-- Macroblock occupancy is invariant under every pointwise-`map` carrier
erasure or lift.  No bond, stability, legality, or production hypothesis is
used: occupancy is a support property and `Option.map` preserves support in
both directions. -/
theorem occupiedBlock_of_map_iff
    (f : bigTile → smallTile)
    (big : Configuration (Geometry.Position simulatorDim) bigTile)
    (small : Configuration (Geometry.Position simulatorDim) smallTile)
    (hmap : ∀ cell, small cell = (big cell).map f)
    (p : Geometry.Position simulatorDim) :
    OccupiedBlock scale small p ↔ OccupiedBlock scale big p := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    change extract scale small p r ≠ none at hr
    change extract scale big p r ≠ none
    intro hnone
    apply hr
    rw [extract_of_map f big small hmap p r, hnone]
    rfl
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    change extract scale big p r ≠ none at hr
    change extract scale small p r ≠ none
    rw [extract_of_map f big small hmap p r]
    cases hbig : extract scale big p r with
    | none => exact (hr hbig).elim
    | some value => simp

/-- Support confinement transports across a carrier erasure in **both**
directions, provided the two block decoders agree on the slice.

The decoder-agreement hypothesis is exactly the price of one-way
erasure.  Occupancy transports freely, but the represented image does not: a
richer carrier alphabet may commit blocks that the erased alphabet cannot.
When the extended alphabet is transparent to the block decoder — the intended
discipline for the propagation writer, whose fresh glues are outside every
accepted seal inventory — this theorem carries first-shell confinement up to
the extended carrier without any production transport, which erasure cannot
provide because bonds only decrease. -/
theorem supportConfined_of_map_iff
    (Rbig : Representation simulatorDim targetDim scale bigTile targetTile)
    (Rsmall : Representation simulatorDim targetDim scale smallTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (f : bigTile → smallTile)
    (big : Configuration (Geometry.Position simulatorDim) bigTile)
    (small : Configuration (Geometry.Position simulatorDim) smallTile)
    (hmap : ∀ cell, small cell = (big cell).map f)
    (hdecode : ∀ q : Geometry.Position targetDim,
      Rbig.decode (extract scale big (slice.embed q)) =
        Rsmall.decode (extract scale small (slice.embed q))) :
    Rbig.SupportConfined slice big ↔ Rsmall.SupportConfined slice small := by
  have himage : Rbig.represented slice big = Rsmall.represented slice small :=
    funext hdecode
  constructor
  · intro hbig p hp
    rw [← himage]
    exact hbig p ((occupiedBlock_of_map_iff f big small hmap p).mp hp)
  · intro hsmall p hp
    rw [himage]
    exact hsmall p ((occupiedBlock_of_map_iff f big small hmap p).mpr hp)

end Erasure

end Blocks

/-! ## 7. Producible states of an aTAM system -/

namespace Simulation

open ATAM

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel]
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {S : System simulatorDim SimulatorLabel}

/-- The single residual obligation of gate D2, at legal-state scope.

Whenever a confined legal state admits a locally enabled attachment whose cell
lies in a currently empty macroblock, that macroblock must be backed after the
placement.  The quantifier ranges over every legal state and every attachment
candidate, so discharging it is automatically robust under arbitrary
interleaving; no run, schedule, or generation index occurs. -/
def FreshBlockBackedLegal
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (S : System simulatorDim SimulatorLabel) : Prop :=
  ∀ (before : S.State) (cell : Geometry.Position simulatorDim)
    (tile : TileType simulatorDim (GluePort SimulatorLabel)),
    R.SupportConfined slice before.1 →
    S.CanAttach before cell tile →
    ¬ Blocks.OccupiedBlock scale before.1 (Blocks.blockIndex scale cell) →
    Blocks.NearRepresented slice
      (R.represented slice (before.1.place cell tile))
      (Blocks.blockIndex scale cell)

/-- The same obligation with producibility of the predecessor available.  This
is the weaker hypothesis, hence the stronger reduction; a construction proof
may use whatever causal information producibility supplies. -/
def FreshBlockBacked
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (S : System simulatorDim SimulatorLabel) : Prop :=
  ∀ (before : S.State) (cell : Geometry.Position simulatorDim)
    (tile : TileType simulatorDim (GluePort SimulatorLabel)),
    S.Producible before →
    R.SupportConfined slice before.1 →
    S.CanAttach before cell tile →
    ¬ Blocks.OccupiedBlock scale before.1 (Blocks.blockIndex scale cell) →
    Blocks.NearRepresented slice
      (R.represented slice (before.1.place cell tile))
      (Blocks.blockIndex scale cell)

theorem FreshBlockBackedLegal.freshBlockBacked
    (h : FreshBlockBackedLegal R slice S) : FreshBlockBacked R slice S :=
  fun before cell tile _ hconfined hattach hfresh =>
    h before cell tile hconfined hattach hfresh

/-- One source-facing aTAM step preserves confinement. -/
theorem supportConfined_of_oneStep
    (hfresh : FreshBlockBacked R slice S)
    {before after : S.State}
    (hproducible : S.Producible before)
    (hbefore : R.SupportConfined slice before.1)
    (hstep : S.OneStep before after) :
    R.SupportConfined slice after.1 := by
  rcases (S.oneStep_iff_exists_canAttach before after).mp hstep with
    ⟨cell, tile, hattach, rfl⟩
  rw [S.attachState_val before cell tile hattach]
  exact R.supportConfined_place slice hattach.2.1 hbefore
    (fun hnot => hfresh before cell tile hproducible hbefore hattach hnot)

/-- Every finite production from the seed stays confined.  The induction is
over `Relation.ReflTransGen` of the unrestricted one-step relation, so it
covers arbitrary interleavings of arbitrary legal attachments. -/
theorem supportConfined_of_finiteProduces
    (hfresh : FreshBlockBacked R slice S)
    (hseed : R.SupportConfined slice S.seed)
    {after : S.State}
    (hproduces : S.FiniteProduces S.seedState after) :
    R.SupportConfined slice after.1 := by
  change Relation.ReflTransGen S.OneStep S.seedState after at hproduces
  induction hproduces with
  | refl => exact hseed
  | @tail middle finish hprefix hstep ih =>
      exact supportConfined_of_oneStep hfresh
        (System.FiniteProduces.toProduces S hprefix) ih hstep

/-- Every producible state stays confined, finite or omega.

The omega branch is not an extra assumption: an omega result is the pointwise
union of its stages, each stage is reached by a finite prefix, and confinement
is closed under that union by `Blocks.Representation.supportConfined_limit`. -/
theorem supportConfined_of_producible
    (hfresh : FreshBlockBacked R slice S)
    (hseed : R.SupportConfined slice S.seed)
    (source : S.State) (hsource : S.Producible source) :
    R.SupportConfined slice source.1 := by
  rcases hsource with hfinite | ⟨run, hlimit⟩
  · exact supportConfined_of_finiteProduces hfresh hseed hfinite
  · subst hlimit
    refine R.supportConfined_limit slice (run.toOmegaChain S) ?_
    intro n
    exact supportConfined_of_finiteProduces hfresh hseed
      (run.finiteProduces_state n)

/-- **The reusable D2 interface.**  The clean-mapping clause of Definition 2.1
for an arbitrary aTAM system, reduced to a confined seed and one fresh
macroblock obligation per legal attachment.

The conclusion is literally the `clean` field of
`Simulation.CanonicalSimulationCertificate`, `Simulation.EquivalentProductions`
and `Simulation.ProductionCore`. -/
theorem mapsCleanly_of_producible
    (hfresh : FreshBlockBacked R slice S)
    (hseed : R.SupportConfined slice S.seed) :
    ∀ source : S.State, S.Producible source → R.MapsCleanly slice source.1 :=
  fun source hsource =>
    (supportConfined_of_producible hfresh hseed source hsource).mapsCleanly

/-- Seed-shaped entry point: an origin-pinned seed whose origin macroblock
decodes is confined, so a decoded-seed witness discharges the base case. -/
theorem mapsCleanly_of_producible_of_originPinned_seed
    (hfresh : FreshBlockBacked R slice S)
    (horigin : Blocks.OriginPinned scale S.seed)
    (horiginRepresented :
      (Geometry.Position.origin : Geometry.Position targetDim) ∈
        (R.represented slice S.seed).support) :
    ∀ source : S.State, S.Producible source → R.MapsCleanly slice source.1 :=
  mapsCleanly_of_producible hfresh
    (R.supportConfined_of_originPinned slice horigin horiginRepresented)

/-! ## 8. A checkable geometric discipline that discharges the obligation -/

/-- The construction discipline behind "clean mapping": a legal attachment may
break into a *fresh* macroblock only when some macroblock within one full-grid
face of it already decodes, in the predecessor state.

This is the form the obligation actually takes in a recursive macroblock
construction.  A child owner block does not decode at the moment its first tile
lands — no seal is present yet — so the fresh block can only be backed by an
already committed neighbour, typically its parent.  Read contrapositively, the
discipline is a *commit-before-reach* ordering condition: no macroblock may be
entered before a face-adjacent macroblock has committed.  That is precisely the
causal fact the propagation writer has to establish. -/
def FreshBlockAdjacentToDecoded
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (S : System simulatorDim SimulatorLabel) : Prop :=
  ∀ (before : S.State) (cell : Geometry.Position simulatorDim)
    (tile : TileType simulatorDim (GluePort SimulatorLabel)),
    S.Producible before →
    S.CanAttach before cell tile →
    ¬ Blocks.OccupiedBlock scale before.1 (Blocks.blockIndex scale cell) →
    ∃ q : Geometry.Position targetDim,
      Blocks.WithinOneFace (Blocks.blockIndex scale cell) (slice.embed q) ∧
        ∃ target, R.decode (Blocks.extract scale before.1 (slice.embed q)) =
          some target

/-- The discipline discharges the fresh-block obligation.  The predecessor's
decode survives the placement by representation validity, so no new decoding
fact is needed. -/
theorem FreshBlockAdjacentToDecoded.freshBlockBacked
    (h : FreshBlockAdjacentToDecoded R slice S) : FreshBlockBacked R slice S := by
  intro before cell tile hproducible _hconfined hattach hnot
  rcases h before cell tile hproducible hattach hnot with
    ⟨q, hnear, target, hdecode⟩
  have hplaced :
      R.decode (Blocks.extract scale (before.1.place cell tile) (slice.embed q)) =
        some target :=
    R.decode_mono
      (Blocks.extract_mono scale
        (Configuration.isSubconfiguration_place hattach.2.1) (slice.embed q))
      hdecode
  exact Blocks.nearRepresented_of_withinOneFace_of_decode R slice
    (before.1.place cell tile) hplaced hnear

/-! ## 9. Behaviour under an additive inventory extension

`ATAM.System.extendInventory` changes only `tileSet`.  These two theorems are
the exact safe-now / re-prove-later boundary for gates C7 and C8. -/

/-- The seed base case is literally unchanged by an additive extension. -/
theorem supportConfined_seed_extendInventory
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (S : System simulatorDim SimulatorLabel)
    (added : Finset (TileType simulatorDim (GluePort SimulatorLabel))) :
    R.SupportConfined slice (S.extendInventory added).seed ↔
      R.SupportConfined slice S.seed :=
  Iff.rfl

/-- The fresh-block obligation is *strictly monotone* in the inventory: the
extended system's obligation restricts to the old system's, never the other
way round.  So this field must be re-proved after C7/C8; only its statement,
and the reduction consuming it, are stable. -/
theorem FreshBlockBackedLegal.restrict
    (S : System simulatorDim SimulatorLabel)
    (added : Finset (TileType simulatorDim (GluePort SimulatorLabel)))
    (h : FreshBlockBackedLegal R slice (S.extendInventory added)) :
    FreshBlockBackedLegal R slice S := by
  intro before cell tile hconfined hattach hnot
  exact h (S.liftState added before) cell tile hconfined
    (S.canAttach_lift added hattach) hnot

/-- One old step remains a step of the enlarged inventory. -/
theorem oneStep_extendInventory
    (S : System simulatorDim SimulatorLabel)
    (added : Finset (TileType simulatorDim (GluePort SimulatorLabel)))
    {before after : S.State} (h : S.OneStep before after) :
    (S.extendInventory added).OneStep (S.liftState added before)
      (S.liftState added after) := by
  rcases h with ⟨position, tile, htile, hfree, hafter⟩
  exact ⟨position, tile, Finset.mem_union_left added htile, hfree, hafter⟩

/-- Finite production lifts along an additive inventory extension. -/
theorem finiteProduces_extendInventory
    (S : System simulatorDim SimulatorLabel)
    (added : Finset (TileType simulatorDim (GluePort SimulatorLabel)))
    {before after : S.State} (h : S.FiniteProduces before after) :
    (S.extendInventory added).FiniteProduces (S.liftState added before)
      (S.liftState added after) := by
  change Relation.ReflTransGen S.OneStep before after at h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail middle finish _hprefix hstep ih =>
      exact ih.tail (oneStep_extendInventory S added hstep)

/-- A genuine omega assembly sequence lifts along an additive inventory
extension, stage by stage. -/
def omegaSequence_extendInventory
    (S : System simulatorDim SimulatorLabel)
    (added : Finset (TileType simulatorDim (GluePort SimulatorLabel)))
    {initial : S.State} (run : S.OmegaSequence initial) :
    (S.extendInventory added).OmegaSequence (S.liftState added initial) where
  state n := S.liftState added (run.state n)
  start := by rw [run.start]
  step n := oneStep_extendInventory S added (run.step n)

/-- The lifted omega sequence has the literally same pointwise-union result. -/
theorem limitState_extendInventory
    (S : System simulatorDim SimulatorLabel)
    (added : Finset (TileType simulatorDim (GluePort SimulatorLabel)))
    {initial : S.State} (run : S.OmegaSequence initial) :
    (omegaSequence_extendInventory S added run).limitState
        (S.extendInventory added) =
      S.liftState added (run.limitState S) :=
  Subtype.ext rfl

/-- Producibility lifts along an additive inventory extension, in both the
finite and the omega branch. -/
theorem producible_extendInventory
    (S : System simulatorDim SimulatorLabel)
    (added : Finset (TileType simulatorDim (GluePort SimulatorLabel)))
    {state : S.State} (h : S.Producible state) :
    (S.extendInventory added).Producible (S.liftState added state) := by
  rcases h with hfinite | ⟨run, hlimit⟩
  · exact Or.inl (finiteProduces_extendInventory S added hfinite)
  · subst hlimit
    exact Or.inr ⟨omegaSequence_extendInventory S added run,
      limitState_extendInventory S added run⟩

/-- The producible-restricted obligation is monotone in the inventory too. -/
theorem FreshBlockBacked.restrict
    (S : System simulatorDim SimulatorLabel)
    (added : Finset (TileType simulatorDim (GluePort SimulatorLabel)))
    (h : FreshBlockBacked R slice (S.extendInventory added)) :
    FreshBlockBacked R slice S := by
  intro before cell tile hproducible hconfined hattach hnot
  exact h (S.liftState added before) cell tile
    (producible_extendInventory S added hproducible) hconfined
    (S.canAttach_lift added hattach) hnot

end Simulation
end Tile


