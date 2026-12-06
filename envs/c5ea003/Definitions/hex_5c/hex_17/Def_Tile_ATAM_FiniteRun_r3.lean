-- Prove2me | Definitions.hex_5c.hex_17.Def_Tile_ATAM_FiniteRun_r3
-- name    : Tile_ATAM_FiniteRun_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-15T17:08:02.350241+00:00
-- url     : https://prove2.me/theorems/5c179cb7-9de9-4cac-b836-2566aae0954f
-- title:
--   Tile.ATAM.FiniteRun
-- statement:
--   Module `Tile.ATAM.FiniteRun` of the tile formalization, verbatim at repository commit `93b58c9d`, with project imports pointing at the sibling definition bundles and diagnostic commands removed. Republished under a new name because platform definitions are immutable and this module's text, or the text of something it imports, changed with the seed-interface repair (ERRATA F5: the seedBond field is deleted; the seed is indexed by its own boundary pattern).
-- source:
--   https://github.com/xiangyazi24/tile/blob/93b58c9d3cf643f7be65e6ca45b598d258fd5ec5/Tile/ATAM/FiniteRun.lean

import Definitions.hex_d1.hex_b9.Def_Tile_ATAM_Sequence_r3

/-!
# Explicit finite placement runs

The reflexive-transitive closure used by the public production relation hides
the chronological placement data needed by window movies.  `PlacementRun`
is an equivalent list-indexed presentation.  It stores no new dynamics: each
list entry is justified by the existing local/global `CanAttach` theorem.
-/

namespace Tile
namespace ATAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A position and fixed-orientation tile proposed as one chronological
placement.  Legality is supplied by `PlacementRun`, not stored in this data. -/
@[ext]
structure Placement (S : System d Label) where
  position : Geometry.Position d
  tile : TileType d (GluePort Label)

/-- A finite chronological list of genuine one-tile attachments. -/
inductive PlacementRun (S : System d Label) :
    S.State → List S.Placement → S.State → Prop
  | nil (state : S.State) : PlacementRun S state [] state
  | cons {before finish : S.State} {placement : S.Placement}
      {rest : List S.Placement}
      (enabled : S.CanAttach before placement.position placement.tile)
      (tail : PlacementRun S
        (S.attachState before placement.position placement.tile enabled)
        rest finish) :
      PlacementRun S before (placement :: rest) finish

namespace PlacementRun

/-- Concatenate two explicit runs whose intermediate state agrees.  The
chronological placement list of the result is the ordinary list append; no
transition is hidden at the join. -/
theorem append (S : System d Label)
    {start middle finish : S.State}
    {left right : List S.Placement}
    (first : S.PlacementRun start left middle)
    (second : S.PlacementRun middle right finish) :
    S.PlacementRun start (left ++ right) finish := by
  induction first with
  | nil => simpa using second
  | @cons before middle placement rest enabled tail ih =>
      simpa only [List.cons_append] using
        PlacementRun.cons enabled (ih second)

/-- A fixed start state and chronological placement list determine a unique
final state.  Enabledness witnesses are propositions and therefore cannot
change the assembly obtained by replaying the list. -/
theorem final_unique (S : System d Label)
    {start firstFinish secondFinish : S.State}
    {placements : List S.Placement}
    (first : S.PlacementRun start placements firstFinish)
    (second : S.PlacementRun start placements secondFinish) :
    firstFinish = secondFinish := by
  induction first generalizing secondFinish with
  | nil =>
      cases second
      rfl
  | @cons before firstFinish placement rest enabled tail ih =>
      cases second with
      | @cons _ secondFinish _ _ enabled' tail' =>
          have henabled : enabled' = enabled := Subsingleton.elim _ _
          subst enabled'
          exact ih tail'

/-- Positions occurring in an explicit chronological placement list. -/
def placedSupport {S : System d Label} (placements : List S.Placement) :
    Set (Geometry.Position d) :=
  {position | ∃ placement ∈ placements, placement.position = position}

/-- A genuine run's final support is exactly its initial support plus its placements. -/
theorem support_eq (S : System d Label)
    {start finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun start placements finish) :
    finish.1.support = start.1.support ∪ placedSupport placements := by
  induction run with
  | nil =>
      ext position
      simp [placedSupport]
  | @cons before finish placement rest enabled tail ih =>
      rw [ih, S.attachState_val, Configuration.support_place]
      ext position
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_setOf_eq,
        placedSupport, List.mem_cons]
      constructor
      · rintro ((rfl | hstart) | ⟨later, hlater, hlaterPosition⟩)
        · exact Or.inr ⟨placement, Or.inl rfl, rfl⟩
        · exact Or.inl hstart
        · exact Or.inr ⟨later, Or.inr hlater, hlaterPosition⟩
      · rintro (hstart | ⟨later, rfl | hlater, hlaterPosition⟩)
        · exact Or.inl (Or.inr hstart)
        · exact Or.inl (Or.inl hlaterPosition.symm)
        · exact Or.inr ⟨later, hlater, hlaterPosition⟩

/-- Split a genuine chronological run after exactly `n` source placements. -/
theorem splitAt (S : System d Label)
    {start finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun start placements finish)
    (n : ℕ) (hn : n ≤ placements.length) :
    ∃ middle : S.State,
      S.PlacementRun start (placements.take n) middle ∧
        S.PlacementRun middle (placements.drop n) finish := by
  induction run generalizing n with
  | @nil state =>
      refine ⟨state, ?_, ?_⟩
      · simpa using PlacementRun.nil state
      · simpa using PlacementRun.nil state
  | @cons before finish placement rest enabled tail ih =>
      cases n with
      | zero =>
          exact ⟨before, PlacementRun.nil before,
            by simpa using PlacementRun.cons enabled tail⟩
      | succ n =>
          have hn' : n ≤ rest.length := by simpa using hn
          rcases ih n hn' with ⟨middle, hleading, htrailing⟩
          exact ⟨middle, PlacementRun.cons enabled hleading, htrailing⟩

/-- Split a run whose placement list is presented as an exact append.  The
intermediate state is produced by the left list and is the start state for the
right list. -/
theorem splitAppend (S : System d Label)
    {start finish : S.State} (left right : List S.Placement)
    (run : S.PlacementRun start (left ++ right) finish) :
    ∃ middle : S.State,
      S.PlacementRun start left middle ∧
        S.PlacementRun middle right finish := by
  induction left generalizing start with
  | nil =>
      exact ⟨start, PlacementRun.nil start, by simpa using run⟩
  | cons placement left ih =>
      cases run with
      | @cons before finish _ _ enabled tail =>
          rcases ih tail with ⟨middle, hleft, hright⟩
          exact ⟨middle, PlacementRun.cons enabled hleft, hright⟩

/-- Forget explicit placement labels to recover ordinary finite production. -/
theorem toFiniteProduces (S : System d Label)
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish) :
    S.FiniteProduces before finish := by
  induction run with
  | nil => exact Relation.ReflTransGen.refl
  | @cons before finish placement rest enabled tail ih =>
      exact (Relation.ReflTransGen.single
        (S.canAttach_oneStep before placement.position placement.tile enabled)).trans ih

/-- Append one genuine attachment to an explicit run. -/
theorem snoc (S : System d Label)
    {before middle finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements middle)
    {placement : S.Placement}
    (enabled : S.CanAttach middle placement.position placement.tile)
    (hfinish : finish =
      S.attachState middle placement.position placement.tile enabled) :
    S.PlacementRun before (placements ++ [placement]) finish := by
  subst finish
  induction run with
  | nil =>
      simp only [List.nil_append]
      exact PlacementRun.cons enabled (PlacementRun.nil _)
  | @cons first middle firstPlacement rest firstEnabled tail ih =>
      simp only [List.cons_append]
      exact PlacementRun.cons firstEnabled (ih enabled)

/-- Every ordinary finite production has an explicit chronological placement
list. -/
theorem exists_of_finiteProduces (S : System d Label)
    {before finish : S.State} (run : S.FiniteProduces before finish) :
    ∃ placements : List S.Placement,
      S.PlacementRun before placements finish := by
  change Relation.ReflTransGen S.OneStep before finish at run
  induction run with
  | refl => exact ⟨[], PlacementRun.nil _⟩
  | @tail middle last hprefix step ih =>
      rcases ih with ⟨placements, hplacements⟩
      rcases (S.oneStep_iff_exists_canAttach middle last).mp step with
        ⟨p, tile, enabled, hfinish⟩
      let placement : S.Placement := ⟨p, tile⟩
      exact ⟨placements ++ [placement],
        hplacements.snoc S enabled hfinish⟩

/-- The empty list has no effect. -/
theorem nil_iff (S : System d Label) (before finish : S.State) :
    S.PlacementRun before [] finish ↔ finish = before := by
  constructor
  · intro run
    cases run
    rfl
  · rintro rfl
    exact PlacementRun.nil _

/-- Every entry of an explicit run belongs to the system inventory. -/
theorem tile_mem (S : System d Label)
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish)
    {placement : S.Placement} (hmem : placement ∈ placements) :
    placement.tile ∈ S.tileSet := by
  induction run with
  | nil => simp at hmem
  | @cons before finish first rest enabled tail ih =>
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact enabled.1
      · exact ih hrest

/-- A run preserves its initial raw configuration. -/
theorem isSubconfiguration (S : System d Label)
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish) :
    Configuration.IsSubconfiguration before.1 finish.1 := by
  induction run with
  | nil => exact Configuration.isSubconfiguration_refl _
  | @cons before finish placement rest enabled tail ih =>
      exact (S.canAttach_oneStep before placement.position placement.tile
        enabled).isSubconfiguration S |>.trans ih

/-- Every advertised placement occurs with its exact tile value in the final
state. -/
theorem final_value_of_mem (S : System d Label)
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish)
    {placement : S.Placement} (hmem : placement ∈ placements) :
    finish.1 placement.position = some placement.tile := by
  induction run with
  | nil => simp at hmem
  | @cons before finish first rest enabled tail ih =>
      rcases List.mem_cons.mp hmem with rfl | hrest
      · have hsub := isSubconfiguration S tail
        apply hsub placement.position placement.tile
        rw [S.attachState_val]
        exact Configuration.place_same _ _ _
      · exact ih hrest

/-- A cell occupied at the start of a suffix cannot be the target of any
placement in that suffix. -/
theorem position_ne_of_start_value (S : System d Label)
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish)
    {p : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (hvalue : before.1 p = some tile)
    {placement : S.Placement} (hmem : placement ∈ placements) :
    placement.position ≠ p := by
  induction run with
  | nil => simp at hmem
  | @cons before finish first rest enabled tail ih =>
      rcases List.mem_cons.mp hmem with rfl | hrest
      · intro heq
        subst p
        rw [enabled.2.1] at hvalue
        contradiction
      · have hnextValue :
            (S.attachState before first.position first.tile enabled).1 p =
              some tile := by
          apply (S.canAttach_oneStep before first.position first.tile enabled)
            |>.isSubconfiguration S p tile hvalue
        exact ih hnextValue hrest

/-- No physical cell can occur twice in a genuine placement history. -/
theorem positions_nodup (S : System d Label)
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish) :
    (placements.map Placement.position).Nodup := by
  induction run with
  | nil => exact List.nodup_nil
  | @cons before finish first rest enabled tail ih =>
      rw [List.map_cons]
      apply List.nodup_cons.mpr
      refine ⟨?_, ih⟩
      intro hposition
      rcases List.mem_map.mp hposition with
        ⟨later, hlaterMem, hlaterPosition⟩
      have hfirstValue :
          (S.attachState before first.position first.tile enabled).1
              first.position = some first.tile := by
        rw [S.attachState_val]
        exact Configuration.place_same _ _ _
      exact (tail.position_ne_of_start_value S hfirstValue hlaterMem)
        hlaterPosition

/-- Every final tile was either already present at the start or was supplied
by one uniquely positioned entry of the placement suffix. -/
theorem start_value_or_exists_placement (S : System d Label)
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish)
    {p : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (hfinal : finish.1 p = some tile) :
    before.1 p = some tile ∨
      ∃ placement ∈ placements,
        placement.position = p ∧ placement.tile = tile := by
  induction run with
  | nil => exact Or.inl hfinal
  | @cons before finish first rest enabled tail ih =>
      rcases ih hfinal with hnext | ⟨placement, hmem, hposition, htile⟩
      · rw [S.attachState_val] at hnext
        by_cases hp : p = first.position
        · subst p
          have hfirstTile : first.tile = tile := by
            exact Option.some.inj
              ((Configuration.place_same before.1 first.position first.tile).symm.trans
                hnext)
          exact Or.inr ⟨first, List.mem_cons_self, rfl, hfirstTile⟩
        · have hstart : before.1 p = some tile := by
            simpa [Configuration.place, hp] using hnext
          exact Or.inl hstart
      · exact Or.inr ⟨placement, List.mem_cons_of_mem first hmem,
          hposition, htile⟩

/-- A cell that is vacant initially and absent from the chronological placement
list remains vacant in the final state. -/
theorem final_vacant_of_start_vacant (S : System d Label)
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish)
    {position : Geometry.Position d}
    (hstart : Configuration.Vacant before.1 position)
    (hpositions : ∀ placement ∈ placements,
      placement.position ≠ position) :
    Configuration.Vacant finish.1 position := by
  unfold Configuration.Vacant at hstart ⊢
  cases hfinish : finish.1 position with
  | none => rfl
  | some tile =>
      exfalso
      rcases start_value_or_exists_placement S run hfinish with
        hvalue | ⟨placement, hmem, hposition, _⟩
      · rw [hstart] at hvalue
        contradiction
      · exact (hpositions placement hmem) hposition

/-- A finite run from a state not satisfying `P` to one satisfying `P`
contains an exact first transition into `P`.  The theorem exposes both run
fragments and the genuine enabled placement at the boundary; no decidability
or monotonicity assumption on `P` is required. -/
theorem exists_first_transition (S : System d Label)
    {start finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun start placements finish)
    (P : S.State → Prop) (hstart : ¬P start) (hfinish : P finish) :
    ∃ (leading : List S.Placement) (placement : S.Placement)
        (trailing : List S.Placement) (before : S.State)
        (enabled : S.CanAttach before placement.position placement.tile),
      placements = leading ++ placement :: trailing ∧
        S.PlacementRun start leading before ∧
          ¬P before ∧
            P (S.attachState before placement.position placement.tile enabled) ∧
              S.PlacementRun
                (S.attachState before placement.position placement.tile enabled)
                trailing finish := by
  classical
  induction run with
  | nil => exact (hstart hfinish).elim
  | @cons before finish first rest firstEnabled tail ih =>
      let next := S.attachState before first.position first.tile firstEnabled
      by_cases hnext : P next
      · refine ⟨[], first, rest, before, firstEnabled, rfl,
          PlacementRun.nil before, hstart, hnext, ?_⟩
        exact tail
      · rcases ih hnext hfinish with
          ⟨leading, placement, trailing, middle, enabled, hrest,
            hleading, hmiddle, hafter, htrailing⟩
        refine ⟨first :: leading, placement, trailing, middle, enabled, ?_, ?_,
          hmiddle, hafter, htrailing⟩
        · simp only [List.cons_append, hrest]
        · exact PlacementRun.cons firstEnabled hleading

end PlacementRun
end System
end ATAM
end Tile


