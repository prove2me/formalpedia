-- Prove2me | Definitions.hex_e4.hex_ed.Def_Tile_ATAM_Replay_r3
-- name    : Tile_ATAM_Replay_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-15T17:08:22.079735+00:00
-- url     : https://prove2.me/theorems/e4ed0b3a-a1ee-4edd-a0fc-9e3e2dcf8669
-- title:
--   Tile.ATAM.Replay
-- statement:
--   Module `Tile.ATAM.Replay` of the tile formalization, verbatim at repository commit `93b58c9d`, with project imports pointing at the sibling definition bundles and diagnostic commands removed. Republished under a new name because platform definitions are immutable and this module's text, or the text of something it imports, changed with the seed-interface repair (ERRATA F5: the seedBond field is deleted; the seed is indexed by its own boundary pattern).
-- source:
--   https://github.com/xiangyazi24/tile/blob/93b58c9d3cf643f7be65e6ca45b598d258fd5ec5/Tile/ATAM/Replay.lean

import Definitions.hex_5c.hex_17.Def_Tile_ATAM_FiniteRun_r3

/-!
# Collision-free replay

Replay is never inferred from a drawn curve.  A labeled route records every
actual cell, tile type, direction, and positive matching bond.  Its theorem
also requires inventory membership, initial vacancy of every new cell, and
pairwise distinct route coordinates.

The second theorem is the finite skip-replay principle: a source history can
be replayed inside any legal intermediate subassembly of a fixed upper result.
Already-present source tiles are skipped; missing ones remain enabled because
attachment strength is monotone under immutable extension.
-/

namespace Tile
namespace ATAM

/-- One oriented positive-bond step from an already present labeled parent to
a proposed labeled child.  The direction is viewed from the child. -/
def PositiveRouteStep {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState)
    (parent child : Geometry.Position d × TileType d PortState) : Prop :=
  ∃ direction,
    Geometry.Position.translate direction.step child.1 = parent.1 ∧
      0 < bondStrength law child.2 parent.2 direction

/-- One parent bond that reaches an explicit threshold.  Unlike
`PositiveRouteStep`, this relation is sufficient for path replay at arbitrary
temperature. -/
def ThresholdRouteStep {d : ℕ} {PortState : Type*} (temperature : ℕ)
    (law : Model.InteractionLaw PortState)
    (parent child : Geometry.Position d × TileType d PortState) : Prop :=
  ∃ direction,
    Geometry.Position.translate direction.step child.1 = parent.1 ∧
      temperature ≤ bondStrength law child.2 parent.2 direction

/-- A positive binding-graph edge together with the endpoint tile values is
exactly an oriented positive replay step from the second endpoint back to the
first.  This removes a recurring diagram-level orientation conversion from
later replay arguments. -/
theorem PositiveRouteStep.of_bonded {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly d PortState}
    {parentPosition childPosition : Geometry.Position d}
    {parentTile childTile : TileType d PortState}
    (hparent : assembly parentPosition = some parentTile)
    (hchild : assembly childPosition = some childTile)
    (hbonded : Bonded law assembly parentPosition childPosition) :
    PositiveRouteStep law (parentPosition, parentTile)
      (childPosition, childTile) := by
  rcases hbonded with ⟨face, hcell, hneighbor, hpositive⟩
  refine ⟨face.direction.opposite, ?_, ?_⟩
  · rw [← hneighbor, ← hcell]
    exact face.mate_neighbor
  · unfold PositiveBond faceStrength at hpositive
    rw [hcell, hneighbor, hparent, hchild] at hpositive
    rw [bondStrength_reverse]
    exact hpositive

/-- Common translation preserves a labeled positive replay step. -/
theorem PositiveRouteStep.translate {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {parent child : Geometry.Position d × TileType d PortState}
    (v : Geometry.Position d) (hstep : PositiveRouteStep law parent child) :
    PositiveRouteStep law
      (Geometry.Position.translate v parent.1, parent.2)
      (Geometry.Position.translate v child.1, child.2) := by
  rcases hstep with ⟨direction, hposition, hstrength⟩
  refine ⟨direction, ?_, hstrength⟩
  ext i
  have hi := congrFun hposition i
  simp only [Geometry.Position.translate_apply] at hi ⊢
  omega

/-- A finite labeled route whose consecutive entries have explicitly oriented
positive matching bonds. -/
inductive PositiveLabeledPath {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) :
    (Geometry.Position d × TileType d PortState) →
      List (Geometry.Position d × TileType d PortState) → Prop
  | nil (parent) : PositiveLabeledPath law parent []
  | cons {parent child rest} :
      PositiveRouteStep law parent child →
      PositiveLabeledPath law child rest →
          PositiveLabeledPath law parent (child :: rest)

/-- Translate every coordinate of a labeled positive path by one common
vector, preserving tile labels and oriented positive bonds. -/
theorem PositiveLabeledPath.translate {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {parent : Geometry.Position d × TileType d PortState}
    {tail : List (Geometry.Position d × TileType d PortState)}
    (v : Geometry.Position d) (hpath : PositiveLabeledPath law parent tail) :
    PositiveLabeledPath law
      (Geometry.Position.translate v parent.1, parent.2)
      (tail.map fun node =>
        (Geometry.Position.translate v node.1, node.2)) := by
  induction hpath with
  | nil => exact .nil _
  | cons hstep _ ih =>
      exact .cons (hstep.translate v) ih

/-- A labeled path in which every child has one predecessor bond already
sufficient at the chosen temperature. -/
inductive ThresholdLabeledPath {d : ℕ} {PortState : Type*}
    (temperature : ℕ) (law : Model.InteractionLaw PortState) :
    (Geometry.Position d × TileType d PortState) →
      List (Geometry.Position d × TileType d PortState) → Prop
  | nil (parent) : ThresholdLabeledPath temperature law parent []
  | cons {parent child rest} :
      ThresholdRouteStep temperature law parent child →
        ThresholdLabeledPath temperature law child rest →
          ThresholdLabeledPath temperature law parent (child :: rest)

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Local enabledness is preserved when replaying into a larger assembly, as
long as the advertised target cell is still vacant. -/
theorem CanAttach.mono (S : System d Label) {small large : S.State}
    {p : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (hattach : S.CanAttach small p tile)
    (hsub : Configuration.IsSubconfiguration small.1 large.1)
    (hfree : Configuration.Vacant large.1 p) :
    S.CanAttach large p tile :=
  ⟨hattach.1, hattach.2.mono hsub hfree⟩

/-- At temperature one, one explicitly oriented positive predecessor bond is
enough to enable a fresh inventory tile. -/
theorem CanAttach.of_positiveRouteStep (S : System d Label)
    (htemperature : S.TemperatureOne) (current : S.State)
    {parent child : Geometry.Position d × TileType d (GluePort Label)}
    (hparent : current.1 parent.1 = some parent.2)
    (hchildInventory : child.2 ∈ S.tileSet)
    (hchildFree : Configuration.Vacant current.1 child.1)
    (hroute : PositiveRouteStep S.glue.interactionLaw parent child) :
    S.CanAttach current child.1 child.2 := by
  rcases hroute with ⟨direction, hposition, hstrength⟩
  have hsupport : SupportingSide S.glue.interactionLaw current.1
      child.1 child.2 direction := by
    unfold SupportingSide contribution
    rw [hposition, hparent]
    exact hstrength
  refine ⟨hchildInventory, ?_⟩
  have henabledOne : EnabledAt 1 S.glue.interactionLaw current.1
      child.1 child.2 :=
    (enabledAt_one_iff S.glue.interactionLaw current.1 child.1 child.2).mpr
      ⟨hchildFree, direction, hsupport⟩
  unfold TemperatureOne at htemperature
  simpa only [htemperature] using henabledOne

/-- One explicitly oriented predecessor bond reaching the system threshold
enables a fresh inventory tile at any temperature. -/
theorem CanAttach.of_thresholdRouteStep (S : System d Label)
    (current : S.State)
    {parent child : Geometry.Position d × TileType d (GluePort Label)}
    (hparent : current.1 parent.1 = some parent.2)
    (hchildInventory : child.2 ∈ S.tileSet)
    (hchildFree : Configuration.Vacant current.1 child.1)
    (hroute : ThresholdRouteStep S.temperature
      S.glue.interactionLaw parent child) :
    S.CanAttach current child.1 child.2 := by
  rcases hroute with ⟨direction, hposition, hstrength⟩
  refine ⟨hchildInventory,
    enabledAt_of_singleSideSufficient hchildFree ⟨direction, ?_⟩⟩
  unfold contribution
  rw [hposition, hparent]
  exact hstrength

/-- Every finite aTAM history preserves its initial configuration. -/
theorem FiniteProduces.isSubconfiguration (S : System d Label)
    {before after : S.State} (h : S.FiniteProduces before after) :
    Configuration.IsSubconfiguration before.1 after.1 := by
  change Relation.ReflTransGen S.OneStep before after at h
  induction h with
  | refl => exact Configuration.isSubconfiguration_refl before.1
  | tail _ hstep ih => exact ih.trans (hstep.isSubconfiguration S)

/-- Every finite-or-omega aTAM production preserves its initial raw
configuration. -/
theorem Produces.isSubconfiguration (S : System d Label)
    {before after : S.State} (h : S.Produces before after) :
    Configuration.IsSubconfiguration before.1 after.1 := by
  rcases h with hfinite | homega
  · exact hfinite.isSubconfiguration S
  · rcases homega with ⟨run, hresult⟩
    subst after
    have hstage := run.stage_le_limitRaw S 0
    rw [run.start] at hstage
    exact hstage

/-- Replay a finite source prefix inside a legal ambient state while staying
below one fixed legal upper assembly.  The result contains both the source
prefix and the ambient state. -/
theorem FiniteProduces.replayInside (S : System d Label)
    {sourceStart sourceFinish ambient upper : S.State}
    (hsource : S.FiniteProduces sourceStart sourceFinish)
    (hfinishUpper : Configuration.IsSubconfiguration sourceFinish.1 upper.1)
    (hstartAmbient : Configuration.IsSubconfiguration sourceStart.1 ambient.1)
    (hambientUpper : Configuration.IsSubconfiguration ambient.1 upper.1) :
    ∃ merged : S.State,
      S.FiniteProduces ambient merged ∧
        Configuration.IsSubconfiguration sourceFinish.1 merged.1 ∧
          Configuration.IsSubconfiguration merged.1 upper.1 := by
  change Relation.ReflTransGen S.OneStep sourceStart sourceFinish at hsource
  induction hsource generalizing ambient upper with
  | refl =>
      exact ⟨ambient, Relation.ReflTransGen.refl,
        hstartAmbient, hambientUpper⟩
  | @tail middle sourceFinish hprefix hstep ih =>
      have hmiddleUpper :
          Configuration.IsSubconfiguration middle.1 upper.1 :=
        (hstep.isSubconfiguration S).trans hfinishUpper
      rcases ih hmiddleUpper hstartAmbient hambientUpper with
        ⟨merged, hambientMerged, hmiddleMerged, hmergedUpper⟩
      rcases (S.oneStep_iff_exists_canAttach middle sourceFinish).mp hstep with
        ⟨p, tile, hattach, rfl⟩
      have hfinishAtP :
          (S.attachState middle p tile hattach).1 p = some tile := by
        rw [S.attachState_val]
        exact Configuration.place_same middle.1 p tile
      have hupperAtP : upper.1 p = some tile :=
        hfinishUpper p tile hfinishAtP
      cases hmergedAtP : merged.1 p with
      | none =>
          have hattachMerged : S.CanAttach merged p tile :=
            hattach.mono S hmiddleMerged hmergedAtP
          let extended := S.attachState merged p tile hattachMerged
          have hmergedStep : S.OneStep merged extended :=
            S.canAttach_oneStep merged p tile hattachMerged
          have hfinishExtended : Configuration.IsSubconfiguration
              (S.attachState middle p tile hattach).1 extended.1 := by
            rw [S.attachState_val, S.attachState_val]
            exact hmiddleMerged.place p tile
          have hextendedUpper :
              Configuration.IsSubconfiguration extended.1 upper.1 := by
            rw [S.attachState_val]
            exact Configuration.place_le_of_le_of_value
              hmergedUpper p tile hupperAtP
          exact ⟨extended, hambientMerged.tail hmergedStep,
            hfinishExtended, hextendedUpper⟩
      | some existing =>
          have hupperExisting : upper.1 p = some existing :=
            hmergedUpper p existing hmergedAtP
          have hexisting : existing = tile :=
            Configuration.value_unique hupperExisting hupperAtP
          subst existing
          have hfinishMerged : Configuration.IsSubconfiguration
              (S.attachState middle p tile hattach).1 merged.1 := by
            rw [S.attachState_val]
            exact Configuration.place_le_of_le_of_value
              hmiddleMerged p tile hmergedAtP
          exact ⟨merged, hambientMerged, hfinishMerged, hmergedUpper⟩

/-- Collision-free subassembly replay.  If an ambient legal state lies between
the start and finish of a finite source history, the missing source steps can
be replayed (and already-present steps skipped) to reach the exact finish. -/
theorem FiniteProduces.replayFromIntermediate (S : System d Label)
    {sourceStart sourceFinish ambient : S.State}
    (hsource : S.FiniteProduces sourceStart sourceFinish)
    (hstartAmbient : Configuration.IsSubconfiguration sourceStart.1 ambient.1)
    (hambientFinish : Configuration.IsSubconfiguration ambient.1 sourceFinish.1) :
    S.FiniteProduces ambient sourceFinish := by
  rcases hsource.replayInside S
      (Configuration.isSubconfiguration_refl sourceFinish.1)
      hstartAmbient hambientFinish with
    ⟨merged, hproduce, hfinishMerged, hmergedFinish⟩
  have hmergedEq : merged = sourceFinish := by
    apply Subtype.ext
    exact hmergedFinish.antisymm hfinishMerged
  simpa [hmergedEq] using hproduce

/-- A fully labeled, collision-free positive-bond route can be replayed from
an occupied endpoint at temperature one.  Besides placing every listed tile,
the returned history is pointwise unchanged off the route.  The latter clause
lets geometric consumers prove that a local replay cannot silently modify a
distant macroblock. -/
theorem replayPositivePath (S : System d Label)
    (htemperature : S.TemperatureOne) (current : S.State)
    (parent : Geometry.Position d × TileType d (GluePort Label))
    (tail : List (Geometry.Position d × TileType d (GluePort Label)))
    (hparent : current.1 parent.1 = some parent.2)
    (hchain : PositiveLabeledPath S.glue.interactionLaw parent tail)
    (hnodup : (tail.map Prod.fst).Nodup)
    (hinventory : ∀ node ∈ tail, node.2 ∈ S.tileSet)
    (hvacant : ∀ node ∈ tail,
      Configuration.Vacant current.1 node.1) :
    ∃ finish : S.State,
      S.FiniteProduces current finish ∧
        (∀ node ∈ tail, finish.1 node.1 = some node.2) ∧
          ∀ p, p ∉ tail.map Prod.fst → finish.1 p = current.1 p := by
  induction tail using List.rec generalizing current parent with
  | nil => exact ⟨current, Relation.ReflTransGen.refl, by simp, by simp⟩
  | cons child rest ih =>
      cases hchain with
      | cons hroute hchainRest =>
          have hchildFree : Configuration.Vacant current.1 child.1 :=
            hvacant child (by simp)
          have hchildInventory : child.2 ∈ S.tileSet :=
            hinventory child (by simp)
          have hattach : S.CanAttach current child.1 child.2 :=
            CanAttach.of_positiveRouteStep S htemperature current hparent
              hchildInventory hchildFree hroute
          let next := S.attachState current child.1 child.2 hattach
          have hcurrentStep : S.OneStep current next :=
            S.canAttach_oneStep current child.1 child.2 hattach
          have hchildAtNext : next.1 child.1 = some child.2 := by
            rw [S.attachState_val]
            exact Configuration.place_same current.1 child.1 child.2
          have hnodupParts : child.1 ∉ rest.map Prod.fst ∧
              (rest.map Prod.fst).Nodup := by
            simpa using (List.nodup_cons.mp hnodup)
          have hrestVacant : ∀ node ∈ rest,
              Configuration.Vacant next.1 node.1 := by
            intro node hnode
            have hne : node.1 ≠ child.1 := by
              intro heq
              apply hnodupParts.1
              exact List.mem_map.mpr ⟨node, hnode, heq⟩
            rw [S.attachState_val]
            unfold Configuration.Vacant
            rw [Configuration.place_of_ne current.1 child.2 hne]
            exact hvacant node (List.mem_cons_of_mem child hnode)
          have hrestInventory : ∀ node ∈ rest, node.2 ∈ S.tileSet := by
            intro node hnode
            exact hinventory node (List.mem_cons_of_mem child hnode)
          rcases ih next child hchildAtNext hchainRest hnodupParts.2
              hrestInventory hrestVacant with
            ⟨finish, hnextFinish, hrestPlaced, hrestUnchanged⟩
          have hnextSubFinish := hnextFinish.isSubconfiguration S
          refine ⟨finish,
            (Relation.ReflTransGen.single hcurrentStep).trans hnextFinish,
            ?_, ?_⟩
          · intro node hnode
            rcases List.mem_cons.mp hnode with hEq | hnode
            · subst node
              exact hnextSubFinish child.1 child.2 hchildAtNext
            · exact hrestPlaced node hnode
          · intro p hp
            have hpParts : p ≠ child.1 ∧ p ∉ rest.map Prod.fst := by
              simpa using hp
            calc
              finish.1 p = next.1 p := hrestUnchanged p hpParts.2
              _ = current.1 p := by
                rw [S.attachState_val]
                exact Configuration.place_of_ne current.1 child.2 hpParts.1

/-- View one labeled route node as the corresponding chronological system
placement.  This small adapter keeps the exact input list visible to clients
that need a `PlacementRun`, rather than only unlabelled finite production. -/
def placementOfNode (S : System d Label)
    (node : Geometry.Position d × TileType d (GluePort Label)) : S.Placement :=
  ⟨node.1, node.2⟩

@[simp]
theorem placementOfNode_position (S : System d Label)
    (node : Geometry.Position d × TileType d (GluePort Label)) :
    (placementOfNode S node).position = node.1 := rfl

@[simp]
theorem placementOfNode_tile (S : System d Label)
    (node : Geometry.Position d × TileType d (GluePort Label)) :
    (placementOfNode S node).tile = node.2 := rfl

/-- Exact-list form of `replayPositivePath`.  A collision-free positive-bond
route at temperature one produces the specified chronological placement list,
while retaining the endpoint and off-route equations used by later physical
protocols. -/
theorem placementRunPositivePath (S : System d Label)
    (htemperature : S.TemperatureOne) (current : S.State)
    (parent : Geometry.Position d × TileType d (GluePort Label))
    (tail : List (Geometry.Position d × TileType d (GluePort Label)))
    (hparent : current.1 parent.1 = some parent.2)
    (hchain : PositiveLabeledPath S.glue.interactionLaw parent tail)
    (hnodup : (tail.map Prod.fst).Nodup)
    (hinventory : ∀ node ∈ tail, node.2 ∈ S.tileSet)
    (hvacant : ∀ node ∈ tail,
      Configuration.Vacant current.1 node.1) :
    ∃ finish : S.State,
      S.PlacementRun current (tail.map (placementOfNode S)) finish ∧
        (∀ node ∈ tail, finish.1 node.1 = some node.2) ∧
          ∀ p, p ∉ tail.map Prod.fst → finish.1 p = current.1 p := by
  induction tail using List.rec generalizing current parent with
  | nil => exact ⟨current, PlacementRun.nil current, by simp, by simp⟩
  | cons child rest ih =>
      cases hchain with
      | cons hroute hchainRest =>
          have hchildFree : Configuration.Vacant current.1 child.1 :=
            hvacant child (by simp)
          have hchildInventory : child.2 ∈ S.tileSet :=
            hinventory child (by simp)
          have hattach : S.CanAttach current child.1 child.2 :=
            CanAttach.of_positiveRouteStep S htemperature current hparent
              hchildInventory hchildFree hroute
          let next := S.attachState current child.1 child.2 hattach
          have hchildAtNext : next.1 child.1 = some child.2 := by
            rw [S.attachState_val]
            exact Configuration.place_same current.1 child.1 child.2
          have hnodupParts : child.1 ∉ rest.map Prod.fst ∧
              (rest.map Prod.fst).Nodup := by
            simpa using (List.nodup_cons.mp hnodup)
          have hrestVacant : ∀ node ∈ rest,
              Configuration.Vacant next.1 node.1 := by
            intro node hnode
            have hne : node.1 ≠ child.1 := by
              intro heq
              apply hnodupParts.1
              exact List.mem_map.mpr ⟨node, hnode, heq⟩
            rw [S.attachState_val]
            unfold Configuration.Vacant
            rw [Configuration.place_of_ne current.1 child.2 hne]
            exact hvacant node (List.mem_cons_of_mem child hnode)
          have hrestInventory : ∀ node ∈ rest, node.2 ∈ S.tileSet := by
            intro node hnode
            exact hinventory node (List.mem_cons_of_mem child hnode)
          rcases ih next child hchildAtNext hchainRest hnodupParts.2
              hrestInventory hrestVacant with
            ⟨finish, hnextFinish, hrestPlaced, hrestUnchanged⟩
          have hnextSubFinish := hnextFinish.isSubconfiguration S
          refine ⟨finish, PlacementRun.cons hattach hnextFinish, ?_, ?_⟩
          · intro node hnode
            rcases List.mem_cons.mp hnode with hEq | hnode
            · subst node
              exact hnextSubFinish child.1 child.2 hchildAtNext
            · exact hrestPlaced node hnode
          · intro p hp
            have hpParts : p ≠ child.1 ∧ p ∉ rest.map Prod.fst := by
              simpa using hp
            calc
              finish.1 p = next.1 p := hrestUnchanged p hpParts.2
              _ = current.1 p := by
                rw [S.attachState_val]
                exact Configuration.place_of_ne current.1 child.2 hpParts.1

/-- Replay a collision-free labeled path whose every edge independently
reaches the system temperature.  Cooperative sites are intentionally absent
from this path language and must be justified by their complete neighborhood.
-/
theorem replayThresholdPath (S : System d Label)
    (current : S.State)
    (parent : Geometry.Position d × TileType d (GluePort Label))
    (tail : List (Geometry.Position d × TileType d (GluePort Label)))
    (hparent : current.1 parent.1 = some parent.2)
    (hchain : ThresholdLabeledPath S.temperature
      S.glue.interactionLaw parent tail)
    (hnodup : (tail.map Prod.fst).Nodup)
    (hinventory : ∀ node ∈ tail, node.2 ∈ S.tileSet)
    (hvacant : ∀ node ∈ tail,
      Configuration.Vacant current.1 node.1) :
    ∃ finish : S.State,
      S.FiniteProduces current finish ∧
        ∀ node ∈ tail, finish.1 node.1 = some node.2 := by
  induction tail using List.rec generalizing current parent with
  | nil => exact ⟨current, Relation.ReflTransGen.refl, by simp⟩
  | cons child rest ih =>
      cases hchain with
      | cons hroute hchainRest =>
          have hchildFree : Configuration.Vacant current.1 child.1 :=
            hvacant child (by simp)
          have hchildInventory : child.2 ∈ S.tileSet :=
            hinventory child (by simp)
          have hattach : S.CanAttach current child.1 child.2 :=
            CanAttach.of_thresholdRouteStep S current hparent
              hchildInventory hchildFree hroute
          let next := S.attachState current child.1 child.2 hattach
          have hcurrentStep : S.OneStep current next :=
            S.canAttach_oneStep current child.1 child.2 hattach
          have hchildAtNext : next.1 child.1 = some child.2 := by
            rw [S.attachState_val]
            exact Configuration.place_same current.1 child.1 child.2
          have hnodupParts : child.1 ∉ rest.map Prod.fst ∧
              (rest.map Prod.fst).Nodup := by
            simpa using (List.nodup_cons.mp hnodup)
          have hrestVacant : ∀ node ∈ rest,
              Configuration.Vacant next.1 node.1 := by
            intro node hnode
            have hne : node.1 ≠ child.1 := by
              intro heq
              apply hnodupParts.1
              exact List.mem_map.mpr ⟨node, hnode, heq⟩
            rw [S.attachState_val]
            unfold Configuration.Vacant
            rw [Configuration.place_of_ne current.1 child.2 hne]
            exact hvacant node (List.mem_cons_of_mem child hnode)
          have hrestInventory : ∀ node ∈ rest, node.2 ∈ S.tileSet := by
            intro node hnode
            exact hinventory node (List.mem_cons_of_mem child hnode)
          rcases ih next child hchildAtNext hchainRest hnodupParts.2
              hrestInventory hrestVacant with
            ⟨finish, hnextFinish, hrestPlaced⟩
          have hnextSubFinish := hnextFinish.isSubconfiguration S
          refine ⟨finish,
            (Relation.ReflTransGen.single hcurrentStep).trans hnextFinish, ?_⟩
          intro node hnode
          rcases List.mem_cons.mp hnode with hEq | hnode
          · subst node
            exact hnextSubFinish child.1 child.2 hchildAtNext
          · exact hrestPlaced node hnode

end System
end ATAM
end Tile


