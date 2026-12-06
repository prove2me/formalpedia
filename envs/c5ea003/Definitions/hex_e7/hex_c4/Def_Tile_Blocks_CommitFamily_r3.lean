-- Prove2me | Definitions.hex_e7.hex_c4.Def_Tile_Blocks_CommitFamily_r3
-- name    : Tile_Blocks_CommitFamily_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-15T18:36:43.005336+00:00
-- url     : https://prove2.me/theorems/e7c40066-a30e-45ee-91b5-0a45ffcccf04
-- title:
--   Tile.Blocks.CommitFamily
-- statement:
--   Module `Tile.Blocks.CommitFamily` of the tile formalization, verbatim at repository commit `93b58c9d`, with project imports pointing at the sibling definition bundles and diagnostic commands removed. Republished under a new name because platform definitions are immutable and this module's text, or the text of something it imports, changed with the seed-interface repair (ERRATA F5: the seedBond field is deleted; the seed is indexed by its own boundary pattern).
-- source:
--   https://github.com/xiangyazi24/tile/blob/93b58c9d3cf643f7be65e6ca45b598d258fd5ec5/Tile/Blocks/CommitFamily.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Definitions.hex_1e.hex_8b.Def_Tile_Blocks_Representation_r3

/-!
# Permanent finite families of commit layouts

A physical compiler may use several seal positions, seal roles, or Boolean
tile alphabets while sharing one semantic code.  The bit alphabet belongs to
the layout because a root bootstrap and a runtime emitter may require distinct
physical roles at the same semantic cells.  This module extends the one-layout
`CommitPattern` idea without weakening `Representation.valid`: commitments
from any two layouts must identify the same target row on every raw content,
not merely on reachable assemblies.
-/

set_option autoImplicit false

namespace Tile.Blocks

/-- The physical cells, Boolean role pair, and exact accepted seal inventory
for one layout.  Keeping the bit roles inside the layout permits physically
disjoint root and runtime alphabets while preserving positive, monotone
occupancy certificates.  A seal may deliberately reuse a bit cell and tile:
for a self-delimiting code, the endpoint receipt is itself the permanent seal. -/
structure CommitLayout
    (simulatorDim : ℕ) (scale : ℕ+) (SimulatorTile : Type*)
    [DecidableEq SimulatorTile] (width : ℕ) where
  bitCell : Fin width → Offset simulatorDim scale
  bitCell_injective : Function.Injective bitCell
  bitTile : Bool → SimulatorTile
  bitTile_injective : Function.Injective bitTile
  sealCell : Offset simulatorDim scale
  sealTiles : Finset SimulatorTile
  sealTiles_nonempty : sealTiles.Nonempty

/-- A finite family of physical layouts for one common semantic code.

`cross_layout_id_unique` is the essential all-content obligation.  It rules
out hybrid raw contents that would commit two layouts to distinct identifiers;
reachable-state chronology alone would be too weak for representation
monotonicity.  No injectivity is required of `targetOf`: identifier uniqueness
already fixes the decoded target, and omitting that redundant field keeps the
executable family independent of semantic target-code validity proofs. -/
structure CommitFamily
    (Layout : Type*) [Fintype Layout] [DecidableEq Layout]
    (simulatorDim : ℕ) (scale : ℕ+)
    (SimulatorTile TargetTile : Type*) [DecidableEq SimulatorTile] where
  targetCount : ℕ
  width : ℕ
  targetOf : Fin targetCount → TargetTile
  code : Fin targetCount → Fin width → Bool
  code_injective : Function.Injective code
  /-- Layout-specific partial physical word. `none` means that this identifier
  imposes no occupancy requirement at that bit cell. -/
  requiredBit : Layout → Fin targetCount → Fin width → Option Bool
  /-- Finite compatibility gate between one physical layout and semantic id. -/
  pairAllowed : Layout → Fin targetCount → Bool
  layout : Layout → CommitLayout simulatorDim scale SimulatorTile width
  layouts : List Layout
  layout_mem : ∀ l, l ∈ layouts
  cross_layout_id_unique :
    ∀ (content : Content simulatorDim scale SimulatorTile)
      (left right : Layout) (a b : Fin targetCount),
      (∃ sealValue, sealValue ∈ (layout left).sealTiles ∧
        content (layout left).sealCell = some sealValue) →
      pairAllowed left a = true →
      (∀ i bit, requiredBit left a i = some bit →
        content ((layout left).bitCell i) =
          some ((layout left).bitTile bit)) →
      (∃ sealValue, sealValue ∈ (layout right).sealTiles ∧
        content (layout right).sealCell = some sealValue) →
      pairAllowed right b = true →
      (∀ i bit, requiredBit right b i = some bit →
        content ((layout right).bitCell i) =
          some ((layout right).bitTile bit)) →
      a = b

namespace CommitFamily

variable {Layout : Type*} [Fintype Layout] [DecidableEq Layout]
  {simulatorDim : ℕ} {scale : ℕ+}
  {SimulatorTile TargetTile : Type*} [DecidableEq SimulatorTile]

abbrev ContentOf
    (_family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile) :=
  Content simulatorDim scale SimulatorTile

/-- Build a commit family whose layouts all read one shared semantic bit strip.
Cross-layout identifier uniqueness then follows from single-valued cells and
injectivity of the bit roles and code words, independently of seal geometry. -/
def ofSharedBitCells
    (targetCount width : ℕ)
    (targetOf : Fin targetCount → TargetTile)
    (code : Fin targetCount → Fin width → Bool)
    (code_injective : Function.Injective code)
    (bitTile : Bool → SimulatorTile)
    (bitTile_injective : Function.Injective bitTile)
    (bitCell : Fin width → Offset simulatorDim scale)
    (bitCell_injective : Function.Injective bitCell)
    (sealCell : Layout → Offset simulatorDim scale)
    (sealTiles : Layout → Finset SimulatorTile)
    (sealTiles_nonempty : ∀ layout, (sealTiles layout).Nonempty)
    (layouts : List Layout)
    (layout_mem : ∀ layout, layout ∈ layouts) :
    CommitFamily Layout simulatorDim scale SimulatorTile TargetTile where
  targetCount := targetCount
  width := width
  targetOf := targetOf
  code := code
  code_injective := code_injective
  requiredBit := fun _layout id index => some (code id index)
  pairAllowed := fun _layout _id => true
  layout layout :=
    { bitCell := bitCell
      bitCell_injective := bitCell_injective
      bitTile := bitTile
      bitTile_injective := bitTile_injective
      sealCell := sealCell layout
      sealTiles := sealTiles layout
      sealTiles_nonempty := sealTiles_nonempty layout }
  layouts := layouts
  layout_mem := layout_mem
  cross_layout_id_unique := by
    intro content _left _right a b _haSeal _haAllowed haCode
      _hbSeal _hbAllowed hbCode
    apply code_injective
    funext i
    apply bitTile_injective
    exact Option.some.inj ((haCode i (code a i) rfl).symm.trans
      (hbCode i (code b i) rfl))

/-- Build a family whose layouts share the same physical cells but may use
layout-specific Boolean tile alphabets.  `bitTile_coherent` is the exact
all-content coupling condition: whenever two layouts demand the same physical
tile at a shared cell, that tile must encode the same Boolean value.  Disjoint
root/runtime alphabets satisfy it because cross-alphabet equality is
impossible; layouts within one alphabet satisfy it by injectivity. -/
def ofSharedCellsWithLayoutTiles
    (targetCount width : ℕ)
    (targetOf : Fin targetCount → TargetTile)
    (code : Fin targetCount → Fin width → Bool)
    (code_injective : Function.Injective code)
    (bitTile : Layout → Bool → SimulatorTile)
    (bitTile_injective : ∀ layout, Function.Injective (bitTile layout))
    (bitTile_coherent : ∀ left right first second,
      bitTile left first = bitTile right second → first = second)
    (bitCell : Fin width → Offset simulatorDim scale)
    (bitCell_injective : Function.Injective bitCell)
    (sealCell : Layout → Offset simulatorDim scale)
    (sealTiles : Layout → Finset SimulatorTile)
    (sealTiles_nonempty : ∀ layout, (sealTiles layout).Nonempty)
    (layouts : List Layout)
    (layout_mem : ∀ layout, layout ∈ layouts) :
    CommitFamily Layout simulatorDim scale SimulatorTile TargetTile where
  targetCount := targetCount
  width := width
  targetOf := targetOf
  code := code
  code_injective := code_injective
  requiredBit := fun _layout id index => some (code id index)
  pairAllowed := fun _layout _id => true
  layout layout :=
    { bitCell := bitCell
      bitCell_injective := bitCell_injective
      bitTile := bitTile layout
      bitTile_injective := bitTile_injective layout
      sealCell := sealCell layout
      sealTiles := sealTiles layout
      sealTiles_nonempty := sealTiles_nonempty layout }
  layouts := layouts
  layout_mem := layout_mem
  cross_layout_id_unique := by
    intro content left right a b _haSeal _haAllowed haCode
      _hbSeal _hbAllowed hbCode
    apply code_injective
    funext i
    apply bitTile_coherent left right
    exact Option.some.inj ((haCode i (code a i) rfl).symm.trans
      (hbCode i (code b i) rfl))

/-- An exact accepted seal role occupies this layout's seal cell. -/
def SealPresent
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    (content : family.ContentOf) (layout : Layout) : Prop :=
  ∃ sealValue, sealValue ∈ (family.layout layout).sealTiles ∧
    content (family.layout layout).sealCell = some sealValue

/-- The layout/id pair is accepted and every bit required by its partial
physical word is present. Full words are the special case where
`requiredBit` is `some` at every index. -/
def CodePresent
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    (content : family.ContentOf) (layout : Layout)
    (id : Fin family.targetCount) : Prop :=
  family.pairAllowed layout id = true ∧
    ∀ i bit, family.requiredBit layout id i = some bit →
      content ((family.layout layout).bitCell i) =
        some ((family.layout layout).bitTile bit)

/-- One layout carries both an accepted seal and its required code fragment. -/
def CommittedId
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    (content : family.ContentOf) (layout : Layout)
    (id : Fin family.targetCount) : Prop :=
  family.SealPresent content layout ∧ family.CodePresent content layout id

/-- A semantic target is committed by some layout and identifier. -/
def Committed
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    (content : family.ContentOf) (target : TargetTile) : Prop :=
  ∃ layout id, family.CommittedId content layout id ∧
    family.targetOf id = target

instance instDecidableSealPresent
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    (content : family.ContentOf) (layout : Layout) :
    Decidable (family.SealPresent content layout) := by
  unfold SealPresent
  infer_instance

instance instDecidableCodePresent
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    (content : family.ContentOf) (layout : Layout)
    (id : Fin family.targetCount) :
    Decidable (family.CodePresent content layout id) := by
  unfold CodePresent
  infer_instance

instance instDecidableCommittedId
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    (content : family.ContentOf) (layout : Layout)
    (id : Fin family.targetCount) :
    Decidable (family.CommittedId content layout id) := by
  unfold CommittedId
  infer_instance

/-- The family field exposes the exact cross-layout uniqueness theorem used by
both finite search and monotonicity. -/
theorem committedId_unique
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    {content : family.ContentOf} {left right : Layout}
    {a b : Fin family.targetCount}
    (ha : family.CommittedId content left a)
    (hb : family.CommittedId content right b) :
    a = b :=
  family.cross_layout_id_unique content left right a b
    ha.1 ha.2.1 ha.2.2 hb.1 hb.2.1 hb.2.2

/-- Commitments from different layouts cannot name distinct semantic targets. -/
theorem committed_target_unique
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    {content : family.ContentOf} {first second : TargetTile}
    (hfirst : family.Committed content first)
    (hsecond : family.Committed content second) :
    first = second := by
  rcases hfirst with ⟨firstLayout, firstId, hfirstId, rfl⟩
  rcases hsecond with ⟨secondLayout, secondId, hsecondId, htarget⟩
  have hid : firstId = secondId :=
    family.committedId_unique hfirstId hsecondId
  simpa only [hid] using htarget

/-! ## Permanence -/

theorem SealPresent.mono
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    {small large : family.ContentOf} {layout : Layout}
    (hsub : Configuration.IsSubconfiguration small large)
    (h : family.SealPresent small layout) :
    family.SealPresent large layout := by
  rcases h with ⟨sealValue, hseal, hvalue⟩
  exact ⟨sealValue, hseal,
    hsub (family.layout layout).sealCell sealValue hvalue⟩

theorem CodePresent.mono
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    {small large : family.ContentOf} {layout : Layout}
    {id : Fin family.targetCount}
    (hsub : Configuration.IsSubconfiguration small large)
    (h : family.CodePresent small layout id) :
    family.CodePresent large layout id := by
  refine ⟨h.1, ?_⟩
  intro i bit hrequired
  exact hsub ((family.layout layout).bitCell i)
    ((family.layout layout).bitTile bit) (h.2 i bit hrequired)

theorem CommittedId.mono
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    {small large : family.ContentOf} {layout : Layout}
    {id : Fin family.targetCount}
    (hsub : Configuration.IsSubconfiguration small large)
    (h : family.CommittedId small layout id) :
    family.CommittedId large layout id :=
  ⟨SealPresent.mono family hsub h.1,
    CodePresent.mono family hsub h.2⟩

/-- A semantic commitment remains present under arbitrary content extension. -/
theorem Committed.mono
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    {small large : family.ContentOf} {target : TargetTile}
    (hsub : Configuration.IsSubconfiguration small large)
    (h : family.Committed small target) :
    family.Committed large target := by
  rcases h with ⟨layout, id, hid, htarget⟩
  exact ⟨layout, id, CommittedId.mono family hsub hid, htarget⟩

/-! ## Executable finite search -/

/-- Every possible physical-layout/semantic-id pair, in the family's
executable layout order. -/
def candidates
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile) :
    List (Layout × Fin family.targetCount) :=
  family.layouts.flatMap fun layout =>
    List.ofFn fun id : Fin family.targetCount => (layout, id)

/-- Find one committed pair.  Cross-layout uniqueness makes the chosen layout
irrelevant to the semantic result. -/
def committedPair?
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    (content : family.ContentOf) :
    Option (Layout × Fin family.targetCount) :=
  family.candidates.find? fun pair =>
    decide (family.CommittedId content pair.1 pair.2)

theorem committedPair?_sound
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    {content : family.ContentOf} {pair : Layout × Fin family.targetCount}
    (h : family.committedPair? content = some pair) :
    family.CommittedId content pair.1 pair.2 := by
  unfold committedPair? at h
  have htrue : decide (family.CommittedId content pair.1 pair.2) = true :=
    List.find?_some
      (p := fun candidate : Layout × Fin family.targetCount =>
        decide (family.CommittedId content candidate.1 candidate.2)) h
  exact of_decide_eq_true htrue

theorem committedPair?_ne_none_of_committedId
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    {content : family.ContentOf} {layout : Layout}
    {id : Fin family.targetCount}
    (h : family.CommittedId content layout id) :
    family.committedPair? content ≠ none := by
  intro hnone
  have hall := (List.find?_eq_none.mp hnone) (layout, id)
  have hmem : (layout, id) ∈ family.candidates := by
    apply List.mem_flatMap.mpr
    exact ⟨layout, family.layout_mem layout,
      List.mem_ofFn.mpr ⟨id, rfl⟩⟩
  have hfalse := hall hmem
  have htrue : decide (family.CommittedId content layout id) = true :=
    decide_eq_true h
  rw [htrue] at hfalse
  contradiction

/-- Decode through any committed pair. -/
def decode
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    (content : family.ContentOf) : Option TargetTile :=
  (family.committedPair? content).map fun pair => family.targetOf pair.2

@[simp]
theorem decode_eq_some_iff
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    {content : family.ContentOf} {target : TargetTile} :
    family.decode content = some target ↔
      ∃ layout id, family.CommittedId content layout id ∧
        family.targetOf id = target := by
  constructor
  · intro hdecode
    unfold decode at hdecode
    cases hfind : family.committedPair? content with
    | none => simp [hfind] at hdecode
    | some pair =>
        simp only [hfind, Option.map_some, Option.some.injEq] at hdecode
        exact ⟨pair.1, pair.2, family.committedPair?_sound hfind, hdecode⟩
  · rintro ⟨layout, id, hid, rfl⟩
    unfold decode
    cases hfind : family.committedPair? content with
    | none => exact (family.committedPair?_ne_none_of_committedId hid hfind).elim
    | some pair =>
        have hpair := family.committedPair?_sound hfind
        have heq : pair.2 = id := family.committedId_unique hpair hid
        simp only [Option.map_some, Option.some.injEq]
        exact congrArg family.targetOf heq

/-- If no layout carries an accepted seal, the finite family cannot decode,
regardless of which bit tiles happen to occupy shared code cells. -/
theorem decode_eq_none_of_forall_not_sealPresent
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    {content : family.ContentOf}
    (hnone : ∀ layout, ¬ family.SealPresent content layout) :
    family.decode content = none := by
  cases hdecode : family.decode content with
  | none => rfl
  | some target =>
      rcases family.decode_eq_some_iff.mp hdecode with
        ⟨layout, _id, hcommitted, _htarget⟩
      exact (hnone layout hcommitted.1).elim

/-- Any committed layout/id certificate determines the decoder result. -/
theorem decode_eq_some_of_committedId
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    {content : family.ContentOf} {layout : Layout}
    {id : Fin family.targetCount}
    (h : family.CommittedId content layout id) :
    family.decode content = some (family.targetOf id) :=
  family.decode_eq_some_iff.mpr ⟨layout, id, h, rfl⟩

/-- The finite-family decoder remains fixed under every raw content extension. -/
theorem decode_mono
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    {small large : family.ContentOf} {target : TargetTile}
    (hsub : Configuration.IsSubconfiguration small large)
    (hdecode : family.decode small = some target) :
    family.decode large = some target := by
  rw [family.decode_eq_some_iff] at hdecode ⊢
  rcases hdecode with ⟨layout, id, hid, htarget⟩
  exact ⟨layout, id, CommittedId.mono family hsub hid, htarget⟩

/-- A finite commit family induces a valid monotone representation. -/
def toRepresentation
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    (targetDim : ℕ) :
    Representation simulatorDim targetDim scale SimulatorTile TargetTile where
  decode := family.decode
  valid := family.decode_mono

end CommitFamily
end Tile.Blocks


