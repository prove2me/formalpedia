-- Prove2me | Definitions.hex_5d.hex_07.Def_Tile_ATAM_Transitivity_r3
-- name    : Tile_ATAM_Transitivity_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-15T17:10:06.05663+00:00
-- url     : https://prove2.me/theorems/5d07f790-3bc5-47ef-a42b-e3c74d672109
-- title:
--   Tile.ATAM.Transitivity
-- statement:
--   Module `Tile.ATAM.Transitivity` of the tile formalization, verbatim at repository commit `93b58c9d`, with project imports pointing at the sibling definition bundles and diagnostic commands removed. Republished under a new name because platform definitions are immutable and this module's text, or the text of something it imports, changed with the seed-interface repair (ERRATA F5: the seedBond field is deleted; the seed is indexed by its own boundary pattern).
-- source:
--   https://github.com/xiangyazi24/tile/blob/93b58c9d3cf643f7be65e6ca45b598d258fd5ec5/Tile/ATAM/Transitivity.lean

import Definitions.hex_f4.hex_be.Def_Tile_ATAM_Locality_r3
import Definitions.hex_e4.hex_ed.Def_Tile_ATAM_Replay_r3
import Definitions.hex_b7.hex_04.Def_Tile_ATAM_TerminalExtension_r3

/-!
# Transitivity of finite-or-omega production

Omega histories cannot be concatenated by ordinal arithmetic: `omega + n`
and `omega + omega` are not literal `Nat`-indexed strict runs.  This module
constructs productive reindexings from finite attachment locality and
irreversible one-cell growth.  No fairness premise is added to the model.
-/

namespace Tile
namespace ATAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Exact local event carried by one source-facing step. -/
structure OneStepEvent (S : System d Label)
    (before after : S.State) where
  position : Geometry.Position d
  tile : TileType d (GluePort Label)
  canAttach : S.CanAttach before position tile
  after_eq : after = S.attachState before position tile canAttach

/-- Every one-step transition has event data. -/
theorem OneStep.event_nonempty (S : System d Label)
    {before after : S.State} (h : S.OneStep before after) :
    Nonempty (OneStepEvent S before after) := by
  rcases (S.oneStep_iff_exists_canAttach before after).mp h with
    ⟨p, tile, hattach, hafter⟩
  exact ⟨⟨p, tile, hattach, hafter⟩⟩

/-- Select the unique added cell and tile of a one-step transition. -/
noncomputable def OneStep.event (S : System d Label)
    {before after : S.State} (h : S.OneStep before after) :
    OneStepEvent S before after :=
  Classical.choice (h.event_nonempty S)

@[simp]
theorem OneStepEvent.after_value (S : System d Label)
    {before after : S.State} (event : OneStepEvent S before after) :
    after.1 event.position = some event.tile := by
  have hraw := congrArg Subtype.val event.after_eq
  calc
    after.1 event.position =
        (S.attachState before event.position event.tile
          event.canAttach).1 event.position := congrFun hraw event.position
    _ = some event.tile := by
      rw [S.attachState_val]
      exact Configuration.place_same _ _ _

theorem OmegaSequence.state_mono (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial)
    {m n : ℕ} (h : m ≤ n) :
    Configuration.IsSubconfiguration (run.state m).1 (run.state n).1 :=
  (run.toOmegaChain S).mono h

theorem OmegaSequence.initial_le_state (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial) (n : ℕ) :
    Configuration.IsSubconfiguration initial.1 (run.state n).1 := by
  have hmono := run.state_mono S (Nat.zero_le n)
  rw [run.start] at hmono
  exact hmono

/-- Prepend one strict step to an omega run. -/
def OmegaSequence.consStep (S : System d Label)
    {first second : S.State} (hstep : S.OneStep first second)
    (run : S.OmegaSequence second) : S.OmegaSequence first where
  state
    | 0 => first
    | n + 1 => run.state n
  start := rfl
  step
    | 0 => by
        change S.OneStep first (run.state 0)
        simpa [run.start] using hstep
    | n + 1 => by
        change S.OneStep (run.state n) (run.state (n + 1))
        exact run.step n

@[simp]
theorem OmegaSequence.consStep_state_zero (S : System d Label)
    {first second : S.State} (hstep : S.OneStep first second)
    (run : S.OmegaSequence second) :
    (run.consStep S hstep).state 0 = first := rfl

@[simp]
theorem OmegaSequence.consStep_state_succ (S : System d Label)
    {first second : S.State} (hstep : S.OneStep first second)
    (run : S.OmegaSequence second) (n : ℕ) :
    (run.consStep S hstep).state (n + 1) = run.state n := rfl

/-- Prepending finitely many cells does not change the pointwise omega union. -/
theorem OmegaSequence.consStep_limitRaw (S : System d Label)
    {first second : S.State} (hstep : S.OneStep first second)
    (run : S.OmegaSequence second) :
    (run.consStep S hstep).limitRaw S = run.limitRaw S := by
  apply Configuration.IsSubconfiguration.antisymm
  · apply (run.consStep S hstep).toOmegaChain S |>.limit_least
    intro n
    cases n with
    | zero =>
        have hsecondLimit := run.stage_le_limitRaw S 0
        rw [run.start] at hsecondLimit
        exact (hstep.isSubconfiguration S).trans hsecondLimit
    | succ n => exact run.stage_le_limitRaw S n
  · apply (run.toOmegaChain S).limit_least
    intro n
    exact (run.consStep S hstep).stage_le_limitRaw S (n + 1)

/-- State-level form of `consStep_limitRaw`. -/
theorem OmegaSequence.consStep_limitState (S : System d Label)
    {first second : S.State} (hstep : S.OneStep first second)
    (run : S.OmegaSequence second) :
    (run.consStep S hstep).limitState S = run.limitState S := by
  apply Subtype.ext
  exact run.consStep_limitRaw S hstep

/-- A finite prefix followed by an omega production is a single strict omega
production. -/
theorem FiniteProduces.transOmegaProduces (S : System d Label)
    {first middle last : S.State}
    (hfinite : S.FiniteProduces first middle)
    (homega : S.OmegaProduces middle last) :
    S.OmegaProduces first last := by
  change Relation.ReflTransGen S.OneStep first middle at hfinite
  induction hfinite generalizing last with
  | refl => exact homega
  | @tail penultimate endpoint hprefix hstep ih =>
      rcases homega with ⟨run, hresult⟩
      have hpenultimateLast : S.OmegaProduces penultimate last := by
        refine ⟨run.consStep S hstep, ?_⟩
        exact (run.consStep_limitState S hstep).trans hresult
      exact ih hpenultimateLast

/-- Left-run approximation with one later limit-enabled tile inserted. -/
noncomputable def OmegaSequence.patchedState (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial)
    (p : Geometry.Position d) (tile : TileType d (GluePort Label))
    (N : ℕ)
    (henabled : ∀ n, N ≤ n → S.CanAttach (run.state n) p tile)
    (k : ℕ) : S.State :=
  S.attachState (run.state (N + k)) p tile
    (henabled (N + k) (Nat.le_add_right N k))

@[simp]
theorem OmegaSequence.patchedState_val (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial)
    (p : Geometry.Position d) (tile : TileType d (GluePort Label))
    (N : ℕ)
    (henabled : ∀ n, N ≤ n → S.CanAttach (run.state n) p tile)
    (k : ℕ) :
    (run.patchedState S p tile N henabled k).1 =
      (run.state (N + k)).1.place p tile := by
  unfold OmegaSequence.patchedState
  rw [S.attachState_val]

/-- Replaying the next left event around the inserted cell is a genuine step. -/
theorem OmegaSequence.patchedState_step (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial)
    (p : Geometry.Position d) (tile : TileType d (GluePort Label))
    (hlimitFree : Configuration.Vacant (run.limitState S).1 p)
    (N : ℕ)
    (henabled : ∀ n, N ≤ n → S.CanAttach (run.state n) p tile)
    (k : ℕ) :
    S.OneStep (run.patchedState S p tile N henabled k)
      (run.patchedState S p tile N henabled (k + 1)) := by
  let n := N + k
  rcases (S.oneStep_iff_exists_canAttach
      (run.state n) (run.state (n + 1))).mp (run.step n) with
    ⟨q, nextTile, hnextAttach, hnextEq⟩
  have hnextRaw : (run.state (n + 1)).1 =
      (run.state n).1.place q nextTile := by
    rw [hnextEq, S.attachState_val]
  have hqNe : q ≠ p := by
    intro heq
    have hnextStage : (run.state (n + 1)).1 q = some nextTile := by
      rw [hnextRaw]
      exact Configuration.place_same _ _ _
    have hlimitValue := run.stage_le_limitRaw S (n + 1)
      q nextTile hnextStage
    change run.limitRaw S p = none at hlimitFree
    rw [heq, hlimitFree] at hlimitValue
    contradiction
  have hcurrentSub : Configuration.IsSubconfiguration
      (run.state n).1
      (run.patchedState S p tile N henabled k).1 := by
    rw [run.patchedState_val]
    exact Configuration.isSubconfiguration_place
      (henabled n (by exact Nat.le_add_right N k)).2.1
  have heventFree : Configuration.Vacant
      (run.patchedState S p tile N henabled k).1 q := by
    rw [run.patchedState_val]
    unfold Configuration.Vacant
    rw [Configuration.place_of_ne _ _ hqNe]
    exact hnextAttach.2.1
  have heventEnabled : S.CanAttach
      (run.patchedState S p tile N henabled k)
      q nextTile :=
    hnextAttach.mono S hcurrentSub heventFree
  have hstep := S.canAttach_oneStep
    (run.patchedState S p tile N henabled k)
    q nextTile heventEnabled
  have hstates : S.attachState
      (run.patchedState S p tile N henabled k)
      q nextTile heventEnabled =
      run.patchedState S p tile N henabled (k + 1) := by
    apply Subtype.ext
    rw [S.attachState_val, run.patchedState_val,
      run.patchedState_val]
    change ((run.state n).1.place p tile).place q nextTile =
      (run.state (N + (k + 1))).1.place p tile
    rw [Configuration.place_comm_of_ne (run.state n).1 tile nextTile hqNe.symm]
    have hindex : n + 1 = N + (k + 1) := by
      simp [n, Nat.add_assoc]
    rw [← hindex, hnextRaw]
  rw [← hstates]
  exact hstep

/-- Strict patched tail after inserting one limit-enabled event. -/
noncomputable def OmegaSequence.patchedRun (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial)
    (p : Geometry.Position d) (tile : TileType d (GluePort Label))
    (hlimitFree : Configuration.Vacant (run.limitState S).1 p)
    (N : ℕ)
    (henabled : ∀ n, N ≤ n → S.CanAttach (run.state n) p tile) :
    S.OmegaSequence (run.patchedState S p tile N henabled 0) where
  state := run.patchedState S p tile N henabled
  start := rfl
  step := run.patchedState_step S p tile hlimitFree N henabled

/-- The patched tail converges exactly to the old limit plus the inserted
tile. -/
theorem OmegaSequence.patchedRun_limitState (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial)
    (p : Geometry.Position d) (tile : TileType d (GluePort Label))
    (hlimitAttach : S.CanAttach (run.limitState S) p tile)
    (N : ℕ)
    (henabled : ∀ n, N ≤ n → S.CanAttach (run.state n) p tile) :
    (run.patchedRun S p tile hlimitAttach.2.1 N henabled).limitState S =
      S.attachState (run.limitState S) p tile hlimitAttach := by
  apply Subtype.ext
  apply Configuration.IsSubconfiguration.antisymm
  · apply (run.patchedRun S p tile hlimitAttach.2.1 N henabled).toOmegaChain S
        |>.limit_least
    intro k
    change Configuration.IsSubconfiguration
      (run.patchedState S p tile N henabled k).1
      (S.attachState (run.limitState S) p tile hlimitAttach).1
    rw [run.patchedState_val, S.attachState_val]
    exact (run.stage_le_limitRaw S (N + k)).place p tile
  · rw [S.attachState_val]
    have hbaseLe : Configuration.IsSubconfiguration
        (run.limitRaw S)
        ((run.patchedRun S p tile hlimitAttach.2.1 N henabled).limitRaw S) := by
      intro q value hlimit
      rcases (run.limitRaw_eq_some_iff S q value).mp hlimit with ⟨m, hm⟩
      have hstage : (run.state (N + m)).1 q = some value :=
        run.state_mono S (Nat.le_add_left m N) q value hm
      have hpatched :
          (run.patchedState S p tile N henabled m).1 q = some value := by
        rw [run.patchedState_val]
        exact Configuration.isSubconfiguration_place
          (henabled (N + m) (Nat.le_add_right N m)).2.1 q value hstage
      exact OmegaSequence.stage_le_limitRaw S
        (run.patchedRun S p tile hlimitAttach.2.1 N henabled)
        m q value hpatched
    have hpAtLimit :
        ((run.patchedRun S p tile hlimitAttach.2.1 N henabled).limitRaw S) p =
          some tile := by
      apply OmegaSequence.stage_le_limitRaw S
        (run.patchedRun S p tile hlimitAttach.2.1 N henabled) 0 p tile
      change (run.patchedState S p tile N henabled 0).1 p = some tile
      rw [run.patchedState_val]
      exact Configuration.place_same _ _ _
    exact Configuration.place_le_of_le_of_value hbaseLe p tile hpAtLimit

/-- An omega production followed by one legal cell has a single strict omega
witness with the same final result. -/
theorem OmegaProduces.transOneStep (S : System d Label)
    {first middle last : S.State}
    (homega : S.OmegaProduces first middle)
    (hstep : S.OneStep middle last) :
    S.OmegaProduces first last := by
  rcases homega with ⟨run, hmiddle⟩
  subst middle
  rcases (S.oneStep_iff_exists_canAttach (run.limitState S) last).mp hstep with
    ⟨p, tile, hattach, rfl⟩
  rcases run.canAttach_eventually_of_limit S hattach with ⟨N, henabled⟩
  let patched := run.patchedRun S p tile hattach.2.1 N henabled
  have hprefix : S.FiniteProduces first
      (run.patchedState S p tile N henabled 0) := by
    change S.dynamics.FiniteProduces first _
    have hrunPrefix := run.finiteProduces_state N
    apply hrunPrefix.tail
    have hattachN := henabled N (Nat.le_refl N)
    change S.OneStep (run.state N)
      (run.patchedState S p tile N henabled 0)
    simpa [OmegaSequence.patchedState] using
      S.canAttach_oneStep (run.state N) p tile hattachN
  apply hprefix.transOmegaProduces S
  refine ⟨patched, ?_⟩
  exact run.patchedRun_limitState S p tile hattach N henabled

/-- An omega production followed by a finite history can be productively
reindexed as one strict omega history. -/
theorem OmegaProduces.transFiniteProduces (S : System d Label)
    {first middle last : S.State}
    (homega : S.OmegaProduces first middle)
    (hfinite : S.FiniteProduces middle last) :
    S.OmegaProduces first last := by
  change Relation.ReflTransGen S.OneStep middle last at hfinite
  induction hfinite with
  | refl => exact homega
  | tail _ hstep ih => exact ih.transOneStep S hstep

omit [DecidableEq Label] in
/-- Once the left approximation agrees with the intermediate omega limit on
an attachment region, the overlay exposes exactly the same local view as the
right prefix. -/
theorem sameAttachmentView_baseOverlay_right
    (base approx later : RawAssembly d (GluePort Label))
    (p : Geometry.Position d)
    (hlater : Configuration.IsSubconfiguration base later)
    (hview : SameAttachmentView approx base p) :
    SameAttachmentView (Configuration.baseOverlay base approx later)
      later p := by
  intro q hq
  cases hbase : base q with
  | none => simp [Configuration.baseOverlay, hbase]
  | some value =>
      have happEq : approx q = some value := by
        exact (hview q hq).trans hbase
      have hlaterValue : later q = some value := hlater q value hbase
      simp [Configuration.baseOverlay, hbase, happEq, hlaterValue]

namespace OmegaDovetail

variable (S : System d Label) {first : S.State}
  (left : S.OmegaSequence first)
  (right : S.OmegaSequence (left.limitState S))

/-- A legal finite state carrying one left approximation and one right prefix,
without prematurely importing unborn cells of the intermediate omega limit. -/
structure Cursor where
  state : S.State
  leftIndex : ℕ
  rightIndex : ℕ
  balanced : rightIndex ≤ leftIndex
  raw_eq : state.1 = Configuration.baseOverlay (left.limitRaw S)
    (left.state leftIndex).1 (right.state rightIndex).1

namespace Cursor

/-- The initial overlay is exactly the original starting state. -/
def initial : Cursor S left right where
  state := first
  leftIndex := 0
  rightIndex := 0
  balanced := Nat.le_refl 0
  raw_eq := by
    have hleft : Configuration.IsSubconfiguration first.1 (left.limitRaw S) := by
      have hstage := left.stage_le_limitRaw S 0
      rw [left.start] at hstage
      exact hstage
    have hoverlay : Configuration.baseOverlay (left.limitRaw S) first.1
        (left.limitRaw S) = first.1 :=
      Configuration.baseOverlay_self_right hleft
    have hrightStart : (right.state 0).1 = left.limitRaw S := by
      have h := congrArg Subtype.val right.start
      exact h
    rw [left.start, hrightStart, hoverlay]

/-- The current left approximation is contained in the cursor state. -/
theorem left_le_state (cursor : Cursor S left right) :
    Configuration.IsSubconfiguration
      (left.state cursor.leftIndex).1 cursor.state.1 := by
  rw [cursor.raw_eq]
  exact Configuration.isSubconfiguration_baseOverlay
    (left.stage_le_limitRaw S cursor.leftIndex)

/-- The cursor state is contained in its current right prefix. -/
theorem state_le_right (cursor : Cursor S left right) :
    Configuration.IsSubconfiguration cursor.state.1
      (right.state cursor.rightIndex).1 := by
  rw [cursor.raw_eq]
  exact Configuration.baseOverlay_isSubconfiguration
    (left.stage_le_limitRaw S cursor.leftIndex)
    (right.initial_le_state S cursor.rightIndex)

/-- Every cursor state lies below the final right omega result. -/
theorem state_le_limit (cursor : Cursor S left right) :
    Configuration.IsSubconfiguration cursor.state.1 (right.limitRaw S) :=
  cursor.state_le_right.trans
    (right.stage_le_limitRaw S cursor.rightIndex)

end Cursor

/-- A genuine one-step cursor transition, together with exact cursor motion. -/
structure Successor (cursor : Cursor S left right) where
  next : Cursor S left right
  step : S.OneStep cursor.state next.state
  index_cases :
    (next.leftIndex = cursor.leftIndex + 1 ∧
      next.rightIndex = cursor.rightIndex) ∨
    (next.leftIndex = cursor.leftIndex ∧
      next.rightIndex = cursor.rightIndex + 1 ∧
      cursor.rightIndex < cursor.leftIndex)

/-- The next supplied left-stream event. -/
noncomputable def leftEvent (cursor : Cursor S left right) :
    OneStepEvent S (left.state cursor.leftIndex)
      (left.state (cursor.leftIndex + 1)) :=
  (left.step cursor.leftIndex).event S

/-- The next supplied right-stream event. -/
noncomputable def rightEvent (cursor : Cursor S left right) :
    OneStepEvent S (right.state cursor.rightIndex)
      (right.state (cursor.rightIndex + 1)) :=
  (right.step cursor.rightIndex).event S

/-- The right-stream event at an explicit source index. -/
noncomputable def rightEventAt (j : ℕ) :
    OneStepEvent S (right.state j) (right.state (j + 1)) :=
  (right.step j).event S

@[simp]
theorem rightEvent_eq_rightEventAt (cursor : Cursor S left right) :
    rightEvent S left right cursor =
      rightEventAt S left right cursor.rightIndex := rfl

/-- A left move is always possible and advances only the left cursor. -/
noncomputable def advanceLeft (cursor : Cursor S left right) :
    Successor S left right cursor := by
  classical
  let event := leftEvent S left right cursor
  have hbaseValue : left.limitRaw S event.position = some event.tile := by
    apply left.stage_le_limitRaw S (cursor.leftIndex + 1)
    exact event.after_value S
  have hfree : Configuration.Vacant cursor.state.1 event.position := by
    change cursor.state.1 event.position = none
    rw [cursor.raw_eq,
      Configuration.baseOverlay_of_base_some _ _ _ hbaseValue]
    exact event.canAttach.2.1
  have henabled : S.CanAttach cursor.state event.position event.tile :=
    event.canAttach.mono S (cursor.left_le_state S left right) hfree
  let nextState := S.attachState cursor.state event.position event.tile henabled
  have hleftRaw : (left.state (cursor.leftIndex + 1)).1 =
      (left.state cursor.leftIndex).1.place event.position event.tile := by
    have hraw := congrArg Subtype.val event.after_eq
    rw [S.attachState_val] at hraw
    exact hraw
  have hrawEq : nextState.1 = Configuration.baseOverlay (left.limitRaw S)
      (left.state (cursor.leftIndex + 1)).1
      (right.state cursor.rightIndex).1 := by
    rw [hleftRaw, Configuration.baseOverlay_place_approx _ _ _ _
      (by simp [hbaseValue]), ← cursor.raw_eq]
    exact S.attachState_val cursor.state event.position event.tile henabled
  let next : Cursor S left right :=
    { state := nextState
      leftIndex := cursor.leftIndex + 1
      rightIndex := cursor.rightIndex
      balanced := cursor.balanced.trans (Nat.le_succ cursor.leftIndex)
      raw_eq := hrawEq }
  refine ⟨next, ?_, Or.inl ⟨rfl, rfl⟩⟩
  exact S.canAttach_oneStep cursor.state event.position event.tile henabled

/-- A ready right event outside the intermediate base advances only the right
cursor. -/
noncomputable def advanceRight (cursor : Cursor S left right)
    (hbehind : cursor.rightIndex < cursor.leftIndex)
    (henabled : S.CanAttach cursor.state
      (rightEvent S left right cursor).position
      (rightEvent S left right cursor).tile) :
    Successor S left right cursor := by
  classical
  let event := rightEvent S left right cursor
  have hbaseFree : left.limitRaw S event.position = none := by
    cases hbase : left.limitRaw S event.position with
    | none => rfl
    | some value =>
        have hrightValue : (right.state cursor.rightIndex).1 event.position =
            some value :=
          right.initial_le_state S cursor.rightIndex event.position value hbase
        rw [event.canAttach.2.1] at hrightValue
        contradiction
  let nextState := S.attachState cursor.state event.position event.tile henabled
  have hrightRaw : (right.state (cursor.rightIndex + 1)).1 =
      (right.state cursor.rightIndex).1.place event.position event.tile := by
    have hraw := congrArg Subtype.val event.after_eq
    rw [S.attachState_val] at hraw
    exact hraw
  have hrawEq : nextState.1 = Configuration.baseOverlay (left.limitRaw S)
      (left.state cursor.leftIndex).1
      (right.state (cursor.rightIndex + 1)).1 := by
    rw [hrightRaw, Configuration.baseOverlay_place_later _ _ _ _ hbaseFree,
      ← cursor.raw_eq]
    exact S.attachState_val cursor.state event.position event.tile henabled
  let next : Cursor S left right :=
    { state := nextState
      leftIndex := cursor.leftIndex
      rightIndex := cursor.rightIndex + 1
      balanced := Nat.succ_le_iff.mpr hbehind
      raw_eq := hrawEq }
  refine ⟨next, ?_, Or.inr ⟨rfl, rfl, hbehind⟩⟩
  exact S.canAttach_oneStep cursor.state event.position event.tile henabled

@[simp]
theorem advanceRight_leftIndex (cursor : Cursor S left right)
    (hbehind : cursor.rightIndex < cursor.leftIndex)
    (henabled : S.CanAttach cursor.state
      (rightEvent S left right cursor).position
      (rightEvent S left right cursor).tile) :
    (advanceRight S left right cursor hbehind henabled).next.leftIndex =
      cursor.leftIndex := rfl

@[simp]
theorem advanceRight_rightIndex (cursor : Cursor S left right)
    (hbehind : cursor.rightIndex < cursor.leftIndex)
    (henabled : S.CanAttach cursor.state
      (rightEvent S left right cursor).position
      (rightEvent S left right cursor).tile) :
    (advanceRight S left right cursor hbehind henabled).next.rightIndex =
      cursor.rightIndex + 1 := rfl

/-- Prefer the next right-stream event whenever it is both causally behind
the available left approximation and already enabled.  Otherwise expose one
more left-stream event. -/
noncomputable def advance (cursor : Cursor S left right) :
    Successor S left right cursor := by
  classical
  by_cases hbehind : cursor.rightIndex < cursor.leftIndex
  · by_cases henabled : S.CanAttach cursor.state
        (rightEvent S left right cursor).position
        (rightEvent S left right cursor).tile
    · exact advanceRight S left right cursor hbehind henabled
    · exact advanceLeft S left right cursor
  · exact advanceLeft S left right cursor

theorem advance_of_right_ready (cursor : Cursor S left right)
    (hbehind : cursor.rightIndex < cursor.leftIndex)
    (henabled : S.CanAttach cursor.state
      (rightEvent S left right cursor).position
      (rightEvent S left right cursor).tile) :
    advance S left right cursor =
      advanceRight S left right cursor hbehind henabled := by
  classical
  simp only [advance, dif_pos hbehind, dif_pos henabled]

/-- Iteration of the productive scheduler. -/
noncomputable def cursor : ℕ → Cursor S left right
  | 0 => Cursor.initial S left right
  | n + 1 => (advance S left right (cursor n)).next

@[simp]
theorem cursor_zero : cursor S left right 0 =
    Cursor.initial S left right := rfl

@[simp]
theorem cursor_succ (n : ℕ) : cursor S left right (n + 1) =
    (advance S left right (cursor S left right n)).next := rfl

/-- The merged cursor states form a strict omega assembly sequence. -/
noncomputable def run : S.OmegaSequence first where
  state n := (cursor S left right n).state
  start := rfl
  step n := (advance S left right (cursor S left right n)).step

@[simp]
theorem run_state (n : ℕ) :
    (run S left right).state n = (cursor S left right n).state := rfl

/-- At each scheduler step exactly one source cursor advances. -/
theorem cursor_index_cases (n : ℕ) :
    (((cursor S left right (n + 1)).leftIndex =
        (cursor S left right n).leftIndex + 1) ∧
      ((cursor S left right (n + 1)).rightIndex =
        (cursor S left right n).rightIndex)) ∨
    (((cursor S left right (n + 1)).leftIndex =
        (cursor S left right n).leftIndex) ∧
      ((cursor S left right (n + 1)).rightIndex =
        (cursor S left right n).rightIndex + 1) ∧
      (cursor S left right n).rightIndex <
        (cursor S left right n).leftIndex) := by
  exact (advance S left right (cursor S left right n)).index_cases

theorem leftIndex_le_succ (n : ℕ) :
    (cursor S left right n).leftIndex ≤
      (cursor S left right (n + 1)).leftIndex := by
  rcases cursor_index_cases S left right n with hleft | hright
  · rw [hleft.1]
    exact Nat.le_succ _
  · rw [hright.1]

theorem rightIndex_le_succ (n : ℕ) :
    (cursor S left right n).rightIndex ≤
      (cursor S left right (n + 1)).rightIndex := by
  rcases cursor_index_cases S left right n with hleft | hright
  · rw [hleft.2]
  · rw [hright.2.1]
    exact Nat.le_succ _

/-- Both source indices are globally monotone. -/
theorem leftIndex_mono : Monotone
    (fun n => (cursor S left right n).leftIndex) :=
  monotone_nat_of_le_succ (leftIndex_le_succ S left right)

theorem rightIndex_mono : Monotone
    (fun n => (cursor S left right n).rightIndex) :=
  monotone_nat_of_le_succ (rightIndex_le_succ S left right)

/-- After `n` strict merged steps, exactly `n` source events have been
consumed. -/
theorem cursor_index_sum (n : ℕ) :
    (cursor S left right n).leftIndex +
      (cursor S left right n).rightIndex = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rcases cursor_index_cases S left right n with hleft | hright
      · rw [hleft.1, hleft.2]
        omega
      · rw [hright.1, hright.2.1]
        omega

/-- By global time `2*k`, at least `k` left-stream events have been exposed.
This quantitative bound is the no-starvation fact for the always-available
left stream. -/
theorem leftIndex_two_mul_lower (k : ℕ) :
    k ≤ (cursor S left right (2 * k)).leftIndex := by
  let current := cursor S left right (2 * k)
  have hsum : current.leftIndex + current.rightIndex = 2 * k :=
    cursor_index_sum S left right (2 * k)
  have hbalanced : current.rightIndex ≤ current.leftIndex := current.balanced
  have htwice : 2 * k ≤ 2 * current.leftIndex := by
    rw [← hsum]
    rw [Nat.two_mul]
    exact Nat.add_le_add_left hbalanced current.leftIndex
  exact Nat.le_of_mul_le_mul_left htwice (by decide)

/-- A right-stream event is enabled in an overlay as soon as the exposed left
prefix agrees with the intermediate limit on that event's finite attachment
region. -/
theorem rightEventAt_canAttach (sourceIndex : ℕ)
    (current : Cursor S left right)
    (hright : current.rightIndex = sourceIndex)
    (hview : SameAttachmentView
      (left.state current.leftIndex).1 (left.limitRaw S)
      (rightEventAt S left right sourceIndex).position) :
    S.CanAttach current.state
      (rightEventAt S left right sourceIndex).position
      (rightEventAt S left right sourceIndex).tile := by
  let event := rightEventAt S left right sourceIndex
  have hlater : Configuration.IsSubconfiguration (left.limitRaw S)
      (right.state current.rightIndex).1 :=
    right.initial_le_state S current.rightIndex
  have hoverlay : SameAttachmentView
      (Configuration.baseOverlay (left.limitRaw S)
        (left.state current.leftIndex).1
        (right.state current.rightIndex).1)
      (right.state current.rightIndex).1 event.position :=
    sameAttachmentView_baseOverlay_right _ _ _ _ hlater hview
  have hsource : EnabledAt S.temperature S.glue.interactionLaw
      (right.state current.rightIndex).1 event.position event.tile := by
    rw [hright]
    exact event.canAttach.2
  refine ⟨event.canAttach.1, ?_⟩
  rw [current.raw_eq]
  exact (enabledAt_iff_of_sameAttachmentView hoverlay event.tile).mpr hsource

/-- Every finite prefix of the right source stream is eventually consumed by
the merged scheduler.  This is the central no-starvation theorem: a pending
right event observes finitely many cells, so the cofinal left stream
eventually exposes enough of the intermediate limit to enable it. -/
theorem rightIndex_cofinal (sourceIndex : ℕ) :
    ∃ n, sourceIndex ≤ (cursor S left right n).rightIndex := by
  induction sourceIndex with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ sourceIndex ih =>
      rcases ih with ⟨n, hn⟩
      by_cases hdone : sourceIndex + 1 ≤
          (cursor S left right n).rightIndex
      · exact ⟨n, hdone⟩
      · have hrightN : (cursor S left right n).rightIndex = sourceIndex := by
          omega
        let event := rightEventAt S left right sourceIndex
        rcases left.eventually_sameAttachmentView S event.position with
          ⟨N, hN⟩
        let K := max n (max N (sourceIndex + 1))
        let t := 2 * K
        have hnK : n ≤ K := by
          simp [K]
        have hNK : N ≤ K := by
          exact le_trans (le_max_left N (sourceIndex + 1))
            (le_max_right n (max N (sourceIndex + 1)))
        have hsourceK : sourceIndex + 1 ≤ K := by
          exact le_trans (le_max_right N (sourceIndex + 1))
            (le_max_right n (max N (sourceIndex + 1)))
        have hKtwo : K ≤ t := by
          dsimp [t]
          omega
        have hnt : n ≤ t := hnK.trans hKtwo
        have hleftK : K ≤ (cursor S left right t).leftIndex := by
          simpa [t] using leftIndex_two_mul_lower S left right K
        have hleftN : N ≤ (cursor S left right t).leftIndex :=
          hNK.trans hleftK
        have hleftSource : sourceIndex + 1 ≤
            (cursor S left right t).leftIndex :=
          hsourceK.trans hleftK
        have hrightSource : sourceIndex ≤
            (cursor S left right t).rightIndex :=
          hn.trans (rightIndex_mono S left right hnt)
        by_cases hdoneLater : sourceIndex + 1 ≤
            (cursor S left right t).rightIndex
        · exact ⟨t, hdoneLater⟩
        · have hrightT :
              (cursor S left right t).rightIndex = sourceIndex := by
            omega
          have hbehind : (cursor S left right t).rightIndex <
              (cursor S left right t).leftIndex := by
            omega
          have hview : SameAttachmentView
              (left.state (cursor S left right t).leftIndex).1
              (left.limitRaw S) event.position :=
            hN _ hleftN
          have henabledAt : S.CanAttach (cursor S left right t).state
              event.position event.tile := by
            exact rightEventAt_canAttach S left right sourceIndex
              (cursor S left right t) hrightT hview
          have henabled : S.CanAttach (cursor S left right t).state
              (rightEvent S left right (cursor S left right t)).position
              (rightEvent S left right (cursor S left right t)).tile := by
            rw [rightEvent_eq_rightEventAt, hrightT]
            exact henabledAt
          have hadvance := advance_of_right_ready S left right
            (cursor S left right t) hbehind henabled
          refine ⟨t + 1, ?_⟩
          rw [cursor_succ, hadvance, advanceRight_rightIndex, hrightT]

theorem leftIndex_cofinal (sourceIndex : ℕ) :
    ∃ n, sourceIndex ≤ (cursor S left right n).leftIndex :=
  ⟨2 * sourceIndex, leftIndex_two_mul_lower S left right sourceIndex⟩

/-- The dovetailed strict run has exactly the second source run's omega
result.  Base cells enter through the cofinal left approximation; cells born
after the intermediate limit enter through the cofinal right prefix. -/
theorem run_limitRaw :
    (run S left right).limitRaw S = right.limitRaw S := by
  apply Configuration.IsSubconfiguration.antisymm
  · apply ((run S left right).toOmegaChain S).limit_least
    intro n
    exact (cursor S left right n).state_le_limit S left right
  · apply (right.toOmegaChain S).limit_least
    intro sourceIndex p tile hsource
    cases hbase : left.limitRaw S p with
    | none =>
        rcases rightIndex_cofinal S left right sourceIndex with ⟨n, hn⟩
        have hlater :
            (right.state (cursor S left right n).rightIndex).1 p =
              some tile :=
          right.state_mono S hn p tile hsource
        have hcursor : (cursor S left right n).state.1 p = some tile := by
          rw [(cursor S left right n).raw_eq,
            Configuration.baseOverlay_of_base_none _ _ _ hbase]
          exact hlater
        exact (run S left right).stage_le_limitRaw S n p tile hcursor
    | some baseTile =>
        rcases (left.limitRaw_eq_some_iff S p baseTile).mp hbase with
          ⟨leftSourceIndex, hleftSource⟩
        rcases leftIndex_cofinal S left right leftSourceIndex with ⟨n, hn⟩
        have happrox :
            (left.state (cursor S left right n).leftIndex).1 p =
              some baseTile :=
          left.state_mono S hn p baseTile hleftSource
        have hbaseAtRight : (right.state sourceIndex).1 p =
            some baseTile :=
          right.initial_le_state S sourceIndex p baseTile hbase
        have htile : baseTile = tile :=
          Configuration.value_unique hbaseAtRight hsource
        have hcursor : (cursor S left right n).state.1 p =
            some baseTile := by
          rw [(cursor S left right n).raw_eq,
            Configuration.baseOverlay_of_base_some _ _ _ hbase]
          exact happrox
        exact (run S left right).stage_le_limitRaw S n p tile
          (by simpa [htile] using hcursor)

theorem run_limitState :
    (run S left right).limitState S = right.limitState S := by
  apply Subtype.ext
  exact run_limitRaw S left right

end OmegaDovetail

/-- Two consecutive omega productions admit one strict `Nat`-indexed omega
witness.  The construction dovetails the two source histories rather than
assuming the invalid ordinal identity `omega + omega = omega`. -/
theorem OmegaProduces.transOmegaProduces (S : System d Label)
    {first middle last : S.State}
    (hleft : S.OmegaProduces first middle)
    (hright : S.OmegaProduces middle last) :
    S.OmegaProduces first last := by
  rcases hleft with ⟨left, hmiddle⟩
  subst middle
  rcases hright with ⟨right, hlast⟩
  subst last
  refine ⟨OmegaDovetail.run S left right, ?_⟩
  exact OmegaDovetail.run_limitState S left right

/-- Finite-or-omega production is transitive. -/
theorem Produces.trans (S : System d Label) {first middle last : S.State}
    (hfirst : S.Produces first middle)
    (hsecond : S.Produces middle last) :
    S.Produces first last := by
  rcases hfirst with hfirstFinite | hfirstOmega
  · rcases hsecond with hsecondFinite | hsecondOmega
    · exact Or.inl (hfirstFinite.trans hsecondFinite)
    · exact Or.inr (hfirstFinite.transOmegaProduces S hsecondOmega)
  · rcases hsecond with hsecondFinite | hsecondOmega
    · exact Or.inr (hfirstOmega.transFiniteProduces S hsecondFinite)
    · exact Or.inr (hfirstOmega.transOmegaProduces S hsecondOmega)

/-- Every producible state has a terminal extension that remains producible
from the system seed. -/
theorem Producible.exists_terminalExtension (S : System d Label)
    {initial : S.State} (hinitial : S.Producible initial) :
    ∃ finish : S.State, S.Producible finish ∧ S.Terminal finish := by
  rcases S.exists_terminalExtension initial with
    ⟨finish, hextension, hterminal⟩
  exact ⟨finish, hinitial.trans S hextension, hterminal⟩

end System
end ATAM
end Tile


